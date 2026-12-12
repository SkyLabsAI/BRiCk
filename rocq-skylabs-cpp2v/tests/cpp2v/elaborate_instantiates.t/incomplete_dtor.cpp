#include <vector>
struct Element;
struct Zone {
    std::vector<Element> entries;
    Zone(Zone&&);
    Zone& operator=(Zone&&);
};
int f(const Zone&) { return 0; }
