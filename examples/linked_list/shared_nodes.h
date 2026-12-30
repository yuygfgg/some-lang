// Benchmark-only C translation of shared_nodes.lang for i64.
// LOCAL_RC and ATOMIC_RC omit claims. The list has only one caller.
#include <stdatomic.h>
#include <stdbool.h>

typedef struct Slot Slot;
enum { SOME = 1, NONE = 2 };

typedef struct {
    Slot *prev;
    uint32_t value_tag;
    int64_t value;
    Slot *next;
} Node;

// Match the native group header and the two Option tags. The final
// owner calls a typed destructor in place of the runtime layout visitor.
struct Slot {
#ifdef LOCAL_RC
    size_t owners;
#else
    atomic_size_t owners;
#endif
    void (*destroy)(Slot *);
    uint32_t node_tag;
    Node node;
};

_Static_assert(sizeof(Slot) == 56, "expected the 64-bit native slot layout");

typedef struct {
    Slot *root;
    size_t count;
} List;

enum { CLAIM = 1, HANDLE = 2 };

static Slot *retain(Slot *slot) {
#ifdef LOCAL_RC
    slot->owners += HANDLE;
#else
    atomic_fetch_add_explicit(&slot->owners, HANDLE, memory_order_relaxed);
#endif
    return slot;
}

static void release(Slot *slot, size_t units) {
#ifdef LOCAL_RC
    slot->owners -= units;
    if (slot->owners != 0)
        return;
#else
    if (atomic_fetch_sub_explicit(&slot->owners, units, memory_order_release) != units)
        return;
    atomic_thread_fence(memory_order_acquire);
#endif
    slot->destroy(slot);
}

static void claim(Slot *slot) {
#ifdef PACKED
    if (atomic_fetch_or_explicit(&slot->owners, CLAIM, memory_order_acquire) & CLAIM)
        abort();
#else
    (void)slot;
#endif
}

static void publish(Slot *slot) {
#ifdef PACKED
    release(slot, CLAIM);
#else
    (void)slot;
#endif
}

static void destroy(Slot *slot) {
    if (slot->node_tag == SOME) {
        release(slot->node.prev, HANDLE);
        release(slot->node.next, HANDLE);
    }
    free(slot);
}

static Slot *new_slot(void) {
    Slot *slot = calloc(1, sizeof(*slot));
    if (!slot)
        abort();
#ifdef LOCAL_RC
    slot->owners = HANDLE;
#else
    atomic_init(&slot->owners, HANDLE);
#endif
    slot->destroy = destroy;
    slot->node_tag = NONE;
    return slot;
}

static Node *open_node(Slot *slot) {
    claim(slot);
    if (slot->node_tag != SOME)
        abort();
    return &slot->node;
}

static Node detach(Slot *slot) {
    Node node = *open_node(slot);
    slot->node_tag = NONE;
    slot->node = (Node){0};
    publish(slot);
    return node;
}

static void init(List *xs) {
    Slot *root = new_slot();
    claim(root);
    root->node = (Node){retain(root), NONE, 0, retain(root)};
    root->node_tag = SOME;
    publish(root);
    *xs = (List){root, 0};
}

// Each step replaces the cursor's owning handle. Reading the value
// takes a second claim, just as move_next() and current() do.
static Slot *step(Slot *at, bool forward) {
    Node *node = open_node(at);
    Slot *other = retain(forward ? node->next : node->prev);
    publish(at);
    release(at, HANDLE);
    return other;
}

static void visit(List *xs, int64_t n) {
    Slot *at = retain(xs->root);
    for (int64_t i = 0; i < n; ++i) {
        at = step(at, true);
        Node *node = open_node(at);
        bool valid = node->value_tag == SOME && node->value == i;
        publish(at);
        if (!valid)
            abort();
    }
    release(at, HANDLE);
}

static void set_next(Slot *left, Slot *incoming) {
    Node *node = open_node(left);
    release(node->next, HANDLE);
    node->next = incoming;
    publish(left);
}

static void push_back(List *xs, int64_t value) {
    Slot *right = retain(xs->root);
    Node *end = open_node(right);
    Slot *left = end->prev;
    Slot *item = new_slot();
    item->node = (Node){retain(left), SOME, value, retain(right)};
    item->node_tag = SOME;
    end->prev = retain(item);
    publish(right);
    set_next(left, item);
    ++xs->count;
    release(left, HANDLE);
    release(right, HANDLE);
}

static int64_t pop_back(List *xs) {
    Slot *at = step(retain(xs->root), false);
    Node node = detach(at);
    if (node.value_tag != SOME)
        abort();

    set_next(node.prev, retain(node.next));
    Node *right = open_node(node.next);
    release(right->prev, HANDLE);
    right->prev = node.prev;
    publish(node.next);
    release(at, HANDLE);
    --xs->count;
    release(node.next, HANDLE);
    return node.value;
}

static void finish(List *xs) {
    Slot *root = xs->root;
    Node end = detach(root);
    if (xs->count || end.value_tag != NONE || end.prev != root || end.next != root)
        abort();
    release(end.prev, HANDLE);
    release(end.next, HANDLE);
    release(root, HANDLE);
}
