struct C {
    template <class T> bool get(T) { return false; }
    template <class T> bool get(this T) { return true; }
};
bool g() { return C{}.get(); }
