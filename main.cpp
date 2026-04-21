// File Storage: key-value database on disk using a B+ tree.
// Keys: (index_string[<=64], value_int). Ordered by (index, value).
// Supports insert, delete, find (list all values for a given index).

#include <cstdio>
#include <cstring>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <string>
#include <algorithm>

// ---------- Constants ----------
static const int KEY_LEN = 65;          // up to 64 bytes + '\0'
static const int ORDER = 100;           // max children in internal node
static const int LEAF_CAP = 100;        // max entries in leaf node
static const int MIN_INTERNAL = (ORDER + 1) / 2;  // min children in internal
static const int MIN_LEAF = (LEAF_CAP + 1) / 2;   // min entries in leaf

// ---------- Key ----------
struct Key {
    char s[KEY_LEN];
    int v;

    Key() { memset(s, 0, KEY_LEN); v = 0; }
    Key(const char *str, int val) {
        memset(s, 0, KEY_LEN);
        strncpy(s, str, KEY_LEN - 1);
        v = val;
    }
    int cmp(const Key &o) const {
        int c = strcmp(s, o.s);
        if (c) return c;
        if (v < o.v) return -1;
        if (v > o.v) return 1;
        return 0;
    }
    bool operator<(const Key &o) const { return cmp(o) < 0; }
    bool operator==(const Key &o) const { return cmp(o) == 0; }
};

// ---------- Internal Node ----------
// Stored on disk. n children, n-1 separator keys (standard B-tree style).
struct InternalNode {
    int isLeaf;     // 0
    int n;          // number of children
    int children[ORDER];    // page offsets
    Key keys[ORDER - 1];    // separator keys; keys[i] is smallest key in child[i+1]'s subtree
};

// Pad LEAF_CAP so sizeof(LeafNode) >= sizeof(InternalNode).
// InternalNode uses (ORDER-1) Keys + ORDER ints; LeafNode uses LEAF_CAP keys + 4 ints.
// With ORDER=100, LEAF_CAP needs enough to cover the size.
// We'll instead define a larger LEAF_CAP and ensure LeafNode >= InternalNode.

// ---------- Leaf Node ----------
struct LeafNode {
    int isLeaf;   // 1
    int n;
    int next;     // next leaf offset, -1 if none
    int prev;     // prev leaf offset, -1 if none
    Key keys[LEAF_CAP];
    // padding to cover any size difference with InternalNode
    char _pad[sizeof(Key) * (ORDER - 1) + sizeof(int) * ORDER + sizeof(int) * 2
              - (sizeof(Key) * LEAF_CAP + sizeof(int) * 4) > 0
              ? (sizeof(Key) * (ORDER - 1) + sizeof(int) * ORDER + sizeof(int) * 2
                 - (sizeof(Key) * LEAF_CAP + sizeof(int) * 4))
              : 1];
};

static const int NODE_SIZE = (int)sizeof(LeafNode) > (int)sizeof(InternalNode)
                              ? (int)sizeof(LeafNode) : (int)sizeof(InternalNode);

// ---------- Header ----------
struct Header {
    int root;       // root offset (or -1 if empty)
    int freeHead;   // head of free list (-1 if none)
    int nextAlloc;  // next fresh allocation offset
    int firstLeaf;  // leftmost leaf (for range scan convenience)
};

// ---------- Disk I/O ----------
static FILE *dataFile = nullptr;
static Header hdr;
static const int HEADER_SIZE = 4096;  // reserve first page for header

static void writeHeader() {
    fseek(dataFile, 0, SEEK_SET);
    fwrite(&hdr, sizeof(Header), 1, dataFile);
    fflush(dataFile);
}

static void readHeader() {
    fseek(dataFile, 0, SEEK_SET);
    fread(&hdr, sizeof(Header), 1, dataFile);
}

static void readNode(int off, void *buf) {
    fseek(dataFile, off, SEEK_SET);
    fread(buf, NODE_SIZE, 1, dataFile);
}

static void writeNode(int off, const void *buf) {
    fseek(dataFile, off, SEEK_SET);
    fwrite(buf, NODE_SIZE, 1, dataFile);
}

static int allocNode() {
    if (hdr.freeHead != -1) {
        int off = hdr.freeHead;
        // free-list link stored where isLeaf would be; read the next pointer (stored in 'n' slot)
        int nextFree;
        fseek(dataFile, off + sizeof(int), SEEK_SET);
        fread(&nextFree, sizeof(int), 1, dataFile);
        hdr.freeHead = nextFree;
        return off;
    }
    int off = hdr.nextAlloc;
    hdr.nextAlloc += NODE_SIZE;
    return off;
}

static void freeNode(int off) {
    // write marker and link
    int marker = -1;  // not a leaf or internal
    fseek(dataFile, off, SEEK_SET);
    fwrite(&marker, sizeof(int), 1, dataFile);
    fwrite(&hdr.freeHead, sizeof(int), 1, dataFile);
    hdr.freeHead = off;
}

// ---------- B+ Tree operations ----------

// Find position of first key >= target in a sorted Key array of size n.
static int lowerBound(const Key *arr, int n, const Key &target) {
    int lo = 0, hi = n;
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        if (arr[mid].cmp(target) < 0) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

// Find position of first separator key > target in internal node keys.
// That gives the child index to descend.
static int childIndex(const Key *arr, int n, const Key &target) {
    // descend to child i where keys[i-1] <= target < keys[i]
    int lo = 0, hi = n;
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        if (arr[mid].cmp(target) <= 0) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

// Buffers
static InternalNode curInt;
static LeafNode curLeaf;

// Insert result from recursion: if splitNew != -1, a split occurred.
struct InsertResult {
    int splitNew;    // new right sibling offset, -1 if none
    Key splitKey;    // key to insert in parent
};

static InsertResult insertRec(int nodeOff, const Key &key);

static InsertResult insertLeaf(int nodeOff, LeafNode &leaf, const Key &key) {
    InsertResult r;
    r.splitNew = -1;

    int pos = lowerBound(leaf.keys, leaf.n, key);
    // duplicate check (shouldn't happen per problem statement)
    if (pos < leaf.n && leaf.keys[pos] == key) {
        return r;
    }

    if (leaf.n < LEAF_CAP) {
        for (int i = leaf.n; i > pos; --i) leaf.keys[i] = leaf.keys[i - 1];
        leaf.keys[pos] = key;
        leaf.n++;
        writeNode(nodeOff, &leaf);
        return r;
    }

    // Split
    LeafNode right;
    right.isLeaf = 1;
    right.n = 0;
    right.next = leaf.next;
    right.prev = nodeOff;

    // Insert into a temp array of LEAF_CAP+1
    Key tmp[LEAF_CAP + 1];
    for (int i = 0; i < pos; ++i) tmp[i] = leaf.keys[i];
    tmp[pos] = key;
    for (int i = pos; i < leaf.n; ++i) tmp[i + 1] = leaf.keys[i];
    int total = LEAF_CAP + 1;
    int leftCnt = total / 2;
    int rightCnt = total - leftCnt;

    leaf.n = leftCnt;
    for (int i = 0; i < leftCnt; ++i) leaf.keys[i] = tmp[i];
    right.n = rightCnt;
    for (int i = 0; i < rightCnt; ++i) right.keys[i] = tmp[leftCnt + i];

    int rightOff = allocNode();
    right.next = leaf.next;
    right.prev = nodeOff;
    leaf.next = rightOff;

    writeNode(nodeOff, &leaf);
    writeNode(rightOff, &right);

    // update prev link of right's next
    if (right.next != -1) {
        LeafNode nxt;
        readNode(right.next, &nxt);
        nxt.prev = rightOff;
        writeNode(right.next, &nxt);
    }

    r.splitNew = rightOff;
    r.splitKey = right.keys[0];
    return r;
}

static InsertResult insertInternal(int nodeOff, InternalNode &node, const Key &key) {
    InsertResult r;
    r.splitNew = -1;

    int idx = childIndex(node.keys, node.n - 1, key);
    int childOff = node.children[idx];
    InsertResult sub = insertRec(childOff, key);
    if (sub.splitNew == -1) return r;

    // Need to insert sub.splitKey at node.keys[idx], sub.splitNew at node.children[idx+1]
    if (node.n < ORDER) {
        for (int i = node.n; i > idx + 1; --i) node.children[i] = node.children[i - 1];
        for (int i = node.n - 1; i > idx; --i) node.keys[i] = node.keys[i - 1];
        node.keys[idx] = sub.splitKey;
        node.children[idx + 1] = sub.splitNew;
        node.n++;
        writeNode(nodeOff, &node);
        return r;
    }

    // Split internal
    // total children = ORDER + 1, total keys = ORDER
    int tmpChildren[ORDER + 1];
    Key tmpKeys[ORDER];
    // copy
    for (int i = 0; i < node.n; ++i) tmpChildren[i] = node.children[i];
    for (int i = 0; i < node.n - 1; ++i) tmpKeys[i] = node.keys[i];
    // insert
    for (int i = node.n; i > idx + 1; --i) tmpChildren[i] = tmpChildren[i - 1];
    tmpChildren[idx + 1] = sub.splitNew;
    for (int i = node.n - 1; i > idx; --i) tmpKeys[i] = tmpKeys[i - 1];
    tmpKeys[idx] = sub.splitKey;
    int totalChildren = ORDER + 1;
    int totalKeys = ORDER;

    int leftChildCnt = totalChildren / 2;
    int rightChildCnt = totalChildren - leftChildCnt;
    // separator key = tmpKeys[leftChildCnt - 1]
    Key sep = tmpKeys[leftChildCnt - 1];

    node.n = leftChildCnt;
    for (int i = 0; i < leftChildCnt; ++i) node.children[i] = tmpChildren[i];
    for (int i = 0; i < leftChildCnt - 1; ++i) node.keys[i] = tmpKeys[i];

    InternalNode right;
    right.isLeaf = 0;
    right.n = rightChildCnt;
    for (int i = 0; i < rightChildCnt; ++i) right.children[i] = tmpChildren[leftChildCnt + i];
    for (int i = 0; i < rightChildCnt - 1; ++i) right.keys[i] = tmpKeys[leftChildCnt + i];

    int rightOff = allocNode();
    writeNode(nodeOff, &node);
    writeNode(rightOff, &right);

    r.splitNew = rightOff;
    r.splitKey = sep;
    return r;
}

static InsertResult insertRec(int nodeOff, const Key &key) {
    int isLeaf;
    fseek(dataFile, nodeOff, SEEK_SET);
    fread(&isLeaf, sizeof(int), 1, dataFile);
    if (isLeaf == 1) {
        LeafNode leaf;
        readNode(nodeOff, &leaf);
        return insertLeaf(nodeOff, leaf, key);
    } else {
        InternalNode node;
        readNode(nodeOff, &node);
        return insertInternal(nodeOff, node, key);
    }
}

static void insertKey(const Key &key) {
    if (hdr.root == -1) {
        LeafNode leaf;
        leaf.isLeaf = 1;
        leaf.n = 1;
        leaf.next = -1;
        leaf.prev = -1;
        leaf.keys[0] = key;
        int off = allocNode();
        writeNode(off, &leaf);
        hdr.root = off;
        hdr.firstLeaf = off;
        writeHeader();
        return;
    }
    InsertResult r = insertRec(hdr.root, key);
    if (r.splitNew != -1) {
        // new root
        InternalNode newRoot;
        newRoot.isLeaf = 0;
        newRoot.n = 2;
        newRoot.children[0] = hdr.root;
        newRoot.children[1] = r.splitNew;
        newRoot.keys[0] = r.splitKey;
        int newRootOff = allocNode();
        writeNode(newRootOff, &newRoot);
        hdr.root = newRootOff;
    }
    // firstLeaf may change if left-most leaf split? No, splitting a leaf keeps its prefix.
    writeHeader();
}

// ---------- Delete ----------
// Returns true if node became underfull (needs rebalance at parent level)
// We'll implement a simpler approach: do the deletion, and only rebalance if absolutely required.
// But for correctness with tight memory we need proper B+tree delete.

// Simpler: delete with merge/redistribute.
// Returns: true if child is now underfull.

static bool removeRec(int nodeOff, const Key &key, bool &found);

static void writeLeaf(int off, LeafNode &l) { writeNode(off, &l); }
static void writeInternalNode(int off, InternalNode &n) { writeNode(off, &n); }

// Rebalance: parent has children[i] underfull. Try redistribute with sibling; else merge.
static void rebalanceChild(InternalNode &parent, int parentOff, int i) {
    int childOff = parent.children[i];
    int childIsLeaf;
    fseek(dataFile, childOff, SEEK_SET);
    fread(&childIsLeaf, sizeof(int), 1, dataFile);

    if (childIsLeaf == 1) {
        LeafNode child;
        readNode(childOff, &child);

        // Try left sibling
        if (i > 0) {
            int leftOff = parent.children[i - 1];
            LeafNode left;
            readNode(leftOff, &left);
            if (left.n > MIN_LEAF) {
                // redistribute: move last key of left to front of child
                for (int j = child.n; j > 0; --j) child.keys[j] = child.keys[j - 1];
                child.keys[0] = left.keys[left.n - 1];
                child.n++;
                left.n--;
                parent.keys[i - 1] = child.keys[0];
                writeLeaf(leftOff, left);
                writeLeaf(childOff, child);
                writeInternalNode(parentOff, parent);
                return;
            }
        }
        // Try right sibling
        if (i + 1 < parent.n) {
            int rightOff = parent.children[i + 1];
            LeafNode right;
            readNode(rightOff, &right);
            if (right.n > MIN_LEAF) {
                child.keys[child.n] = right.keys[0];
                child.n++;
                for (int j = 0; j < right.n - 1; ++j) right.keys[j] = right.keys[j + 1];
                right.n--;
                parent.keys[i] = right.keys[0];
                writeLeaf(rightOff, right);
                writeLeaf(childOff, child);
                writeInternalNode(parentOff, parent);
                return;
            }
        }
        // Merge
        if (i > 0) {
            int leftOff = parent.children[i - 1];
            LeafNode left;
            readNode(leftOff, &left);
            // merge child into left
            for (int j = 0; j < child.n; ++j) left.keys[left.n + j] = child.keys[j];
            left.n += child.n;
            left.next = child.next;
            writeLeaf(leftOff, left);
            if (child.next != -1) {
                LeafNode nxt;
                readNode(child.next, &nxt);
                nxt.prev = leftOff;
                writeLeaf(child.next, nxt);
            }
            freeNode(childOff);
            // remove parent.keys[i-1] and parent.children[i]
            for (int j = i - 1; j < parent.n - 2; ++j) parent.keys[j] = parent.keys[j + 1];
            for (int j = i; j < parent.n - 1; ++j) parent.children[j] = parent.children[j + 1];
            parent.n--;
            writeInternalNode(parentOff, parent);
        } else {
            // merge right into child
            int rightOff = parent.children[i + 1];
            LeafNode right;
            readNode(rightOff, &right);
            for (int j = 0; j < right.n; ++j) child.keys[child.n + j] = right.keys[j];
            child.n += right.n;
            child.next = right.next;
            writeLeaf(childOff, child);
            if (right.next != -1) {
                LeafNode nxt;
                readNode(right.next, &nxt);
                nxt.prev = childOff;
                writeLeaf(right.next, nxt);
            }
            freeNode(rightOff);
            for (int j = i; j < parent.n - 2; ++j) parent.keys[j] = parent.keys[j + 1];
            for (int j = i + 1; j < parent.n - 1; ++j) parent.children[j] = parent.children[j + 1];
            parent.n--;
            writeInternalNode(parentOff, parent);
        }
    } else {
        // internal child
        InternalNode child;
        readNode(childOff, &child);

        if (i > 0) {
            int leftOff = parent.children[i - 1];
            InternalNode left;
            readNode(leftOff, &left);
            if (left.n > MIN_INTERNAL) {
                // redistribute: bring parent.keys[i-1] down as child's first key, promote left's last key
                for (int j = child.n - 1; j >= 0; --j) child.children[j + 1] = child.children[j];
                for (int j = child.n - 2; j >= 0; --j) child.keys[j + 1] = child.keys[j];
                child.keys[0] = parent.keys[i - 1];
                child.children[0] = left.children[left.n - 1];
                child.n++;
                parent.keys[i - 1] = left.keys[left.n - 2];
                left.n--;
                writeInternalNode(leftOff, left);
                writeInternalNode(childOff, child);
                writeInternalNode(parentOff, parent);
                return;
            }
        }
        if (i + 1 < parent.n) {
            int rightOff = parent.children[i + 1];
            InternalNode right;
            readNode(rightOff, &right);
            if (right.n > MIN_INTERNAL) {
                child.keys[child.n - 1] = parent.keys[i];
                child.children[child.n] = right.children[0];
                child.n++;
                parent.keys[i] = right.keys[0];
                for (int j = 0; j < right.n - 2; ++j) right.keys[j] = right.keys[j + 1];
                for (int j = 0; j < right.n - 1; ++j) right.children[j] = right.children[j + 1];
                right.n--;
                writeInternalNode(rightOff, right);
                writeInternalNode(childOff, child);
                writeInternalNode(parentOff, parent);
                return;
            }
        }
        // Merge
        if (i > 0) {
            int leftOff = parent.children[i - 1];
            InternalNode left;
            readNode(leftOff, &left);
            // bring parent.keys[i-1] down
            left.keys[left.n - 1] = parent.keys[i - 1];
            for (int j = 0; j < child.n - 1; ++j) left.keys[left.n + j] = child.keys[j];
            for (int j = 0; j < child.n; ++j) left.children[left.n + j] = child.children[j];
            left.n += child.n;
            writeInternalNode(leftOff, left);
            freeNode(childOff);
            for (int j = i - 1; j < parent.n - 2; ++j) parent.keys[j] = parent.keys[j + 1];
            for (int j = i; j < parent.n - 1; ++j) parent.children[j] = parent.children[j + 1];
            parent.n--;
            writeInternalNode(parentOff, parent);
        } else {
            int rightOff = parent.children[i + 1];
            InternalNode right;
            readNode(rightOff, &right);
            child.keys[child.n - 1] = parent.keys[i];
            for (int j = 0; j < right.n - 1; ++j) child.keys[child.n + j] = right.keys[j];
            for (int j = 0; j < right.n; ++j) child.children[child.n + j] = right.children[j];
            child.n += right.n;
            writeInternalNode(childOff, child);
            freeNode(rightOff);
            for (int j = i; j < parent.n - 2; ++j) parent.keys[j] = parent.keys[j + 1];
            for (int j = i + 1; j < parent.n - 1; ++j) parent.children[j] = parent.children[j + 1];
            parent.n--;
            writeInternalNode(parentOff, parent);
        }
    }
}

static bool removeRec(int nodeOff, const Key &key, bool &found) {
    int isLeaf;
    fseek(dataFile, nodeOff, SEEK_SET);
    fread(&isLeaf, sizeof(int), 1, dataFile);
    if (isLeaf == 1) {
        LeafNode leaf;
        readNode(nodeOff, &leaf);
        int pos = lowerBound(leaf.keys, leaf.n, key);
        if (pos >= leaf.n || !(leaf.keys[pos] == key)) {
            found = false;
            return false;
        }
        found = true;
        for (int i = pos; i < leaf.n - 1; ++i) leaf.keys[i] = leaf.keys[i + 1];
        leaf.n--;
        writeLeaf(nodeOff, leaf);
        return leaf.n < MIN_LEAF;
    } else {
        InternalNode node;
        readNode(nodeOff, &node);
        int idx = childIndex(node.keys, node.n - 1, key);
        bool underflow = removeRec(node.children[idx], key, found);
        if (!found) return false;
        // Update separator key if idx > 0 (smallest key of child[idx] may have changed)
        // Read fresh child's first key.
        // Simpler: after delete, just fix separator for idx>0
        if (idx > 0) {
            // find first key of child subtree
            int cOff = node.children[idx];
            int cLeaf;
            fseek(dataFile, cOff, SEEK_SET);
            fread(&cLeaf, sizeof(int), 1, dataFile);
            Key fk;
            int cur = cOff;
            while (true) {
                int il;
                fseek(dataFile, cur, SEEK_SET);
                fread(&il, sizeof(int), 1, dataFile);
                if (il == 1) {
                    LeafNode l;
                    readNode(cur, &l);
                    if (l.n > 0) fk = l.keys[0];
                    break;
                } else {
                    InternalNode n;
                    readNode(cur, &n);
                    cur = n.children[0];
                }
            }
            // Reload node (it's unchanged here since rebalance hasn't happened)
            readNode(nodeOff, &node);
            node.keys[idx - 1] = fk;
            writeInternalNode(nodeOff, node);
        }

        if (underflow) {
            // Reload node (may have changed), but we haven't modified it
            readNode(nodeOff, &node);
            rebalanceChild(node, nodeOff, idx);
            return node.n < MIN_INTERNAL;
        }
        return false;
    }
}

static void deleteKey(const Key &key) {
    if (hdr.root == -1) return;
    bool found = false;
    removeRec(hdr.root, key, found);
    if (!found) return;

    // Check if root needs collapse
    int isLeaf;
    fseek(dataFile, hdr.root, SEEK_SET);
    fread(&isLeaf, sizeof(int), 1, dataFile);
    if (isLeaf == 1) {
        LeafNode leaf;
        readNode(hdr.root, &leaf);
        if (leaf.n == 0) {
            freeNode(hdr.root);
            hdr.root = -1;
            hdr.firstLeaf = -1;
        }
    } else {
        InternalNode node;
        readNode(hdr.root, &node);
        if (node.n == 1) {
            int newRoot = node.children[0];
            freeNode(hdr.root);
            hdr.root = newRoot;
        }
    }
    // update firstLeaf
    if (hdr.root != -1) {
        int cur = hdr.root;
        while (true) {
            int il;
            fseek(dataFile, cur, SEEK_SET);
            fread(&il, sizeof(int), 1, dataFile);
            if (il == 1) { hdr.firstLeaf = cur; break; }
            InternalNode n;
            readNode(cur, &n);
            cur = n.children[0];
        }
    }
    writeHeader();
}

// ---------- Find ----------
// Traverse to first leaf with key >= (index, INT_MIN) and output all values while index matches.
static void findKey(const char *index, std::string &out) {
    if (hdr.root == -1) {
        out = "null";
        return;
    }
    Key target(index, 0);  // we want smallest with this index (value=0 is min since non-negative)
    // descend
    int cur = hdr.root;
    while (true) {
        int il;
        fseek(dataFile, cur, SEEK_SET);
        fread(&il, sizeof(int), 1, dataFile);
        if (il == 1) break;
        InternalNode n;
        readNode(cur, &n);
        int idx = childIndex(n.keys, n.n - 1, target);
        cur = n.children[idx];
    }
    // walk leaves
    bool any = false;
    out.clear();
    char buf[16];
    while (cur != -1) {
        LeafNode l;
        readNode(cur, &l);
        int pos = lowerBound(l.keys, l.n, target);
        if (pos >= l.n) {
            // no match here; but since target was (index,0) and values non-negative,
            // if pos==l.n, means all keys in this leaf < target; go next
            cur = l.next;
            continue;
        }
        bool stop = false;
        for (int i = pos; i < l.n; ++i) {
            if (strcmp(l.keys[i].s, index) == 0) {
                if (any) out += ' ';
                snprintf(buf, sizeof(buf), "%d", l.keys[i].v);
                out += buf;
                any = true;
            } else {
                stop = true;
                break;
            }
        }
        if (stop) break;
        cur = l.next;
    }
    if (!any) out = "null";
}

// ---------- Main ----------
int main() {
    const char *filename = "data.db";
    // check existence
    FILE *f = fopen(filename, "r+b");
    if (!f) {
        f = fopen(filename, "w+b");
        if (!f) return 1;
        dataFile = f;
        hdr.root = -1;
        hdr.freeHead = -1;
        hdr.nextAlloc = HEADER_SIZE;
        hdr.firstLeaf = -1;
        writeHeader();
    } else {
        dataFile = f;
        readHeader();
    }

    // Fast I/O via stdio
    int n;
    if (scanf("%d", &n) != 1) return 0;
    char cmd[16];
    char idx[128];
    int val;
    std::string out;
    out.reserve(1024);

    // Use a large output buffer
    static char outbuf[1 << 16];
    setvbuf(stdout, outbuf, _IOFBF, sizeof(outbuf));

    for (int i = 0; i < n; ++i) {
        if (scanf("%15s", cmd) != 1) break;
        if (cmd[0] == 'i') {
            scanf("%127s %d", idx, &val);
            Key k(idx, val);
            insertKey(k);
        } else if (cmd[0] == 'd') {
            scanf("%127s %d", idx, &val);
            Key k(idx, val);
            deleteKey(k);
        } else {
            scanf("%127s", idx);
            findKey(idx, out);
            fwrite(out.data(), 1, out.size(), stdout);
            fputc('\n', stdout);
        }
    }

    fflush(stdout);
    fclose(dataFile);
    return 0;
}
