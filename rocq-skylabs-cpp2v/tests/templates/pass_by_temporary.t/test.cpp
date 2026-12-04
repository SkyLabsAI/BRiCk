struct MoveOnly {
    MoveOnly(MoveOnly &&);
};

// Clang does not compute the properties of the implicit constructors here.
template<class T>
struct Implicit {
    MoveOnly m;
    T t;
};

template<class T>
struct CopyOnly {
    T t;
    CopyOnly(const CopyOnly &);
};
