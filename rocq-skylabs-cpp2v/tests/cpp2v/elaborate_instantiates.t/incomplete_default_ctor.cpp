#include <memory>
struct Camera;
struct Meta {
    std::unique_ptr<Camera> cam;
    Meta() = default;
    Meta(const Meta&) = delete;
    ~Meta();
};
int f(const Meta&) { return 0; }
