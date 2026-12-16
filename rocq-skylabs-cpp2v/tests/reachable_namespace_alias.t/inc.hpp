namespace api {
struct Item {
    int x;
};
template <typename T> int function(T value) { return value; }
} // namespace api
namespace public_api = api;
namespace dead_alias = api;
