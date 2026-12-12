#include "included.hpp"

struct pair_value {
    int first;
    int second;
};

template <typename T> T template_identity(T value) {
    T copy = value;
    return copy;
}

template <typename T> int dependent_location(T value) {
    return T::location_member(value);
}

int ordinary_location(int input) {
    auto [left, right] = pair_value{input, input};
    int result = HEADER_PLUS_ONE(input);
    return result + left + right;
}

int classify(int value) {
    switch (value) {
    case 0: {
        int copy = value;
        return copy;
    }
    case 1:
    default:
        return 2;
    }
}

template int template_identity<int>(int);

template<class T> int call(T arg) { return T::template f<int>(arg); }

int two_references() {
    int first = header_only_location(1);
    int second = header_only_location(2);
    return first + second;
}
