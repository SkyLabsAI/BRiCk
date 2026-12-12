#include <vector>
struct Element;
struct Zone {
    std::vector<Element> entries;
    Zone(Zone&&) = default;
    Zone& operator=(Zone&&);
    ~Zone();
};
int f(const Zone&) { return 0; }
