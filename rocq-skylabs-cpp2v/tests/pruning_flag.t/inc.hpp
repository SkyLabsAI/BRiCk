struct LiveHeader {
    int value;
};

inline int live_header(LiveHeader value) { return value.value; }

struct DeadHeader {
    int value;
};

inline int dead_header(DeadHeader value) { return value.value; }
