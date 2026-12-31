struct C {
    template <class T> bool get(T) { return false; }
    template <class T> bool get(this T) { return true; }
};
bool f() { return C{}.get(C{}); }
