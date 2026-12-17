extern "C" int printf(const char*, ...);
struct VB { long v = 1; };
struct Dv : virtual VB { long d = 2; };
struct Base { virtual VB* get() { return nullptr; } };
struct Der : Base { Dv x; Dv* get() override { return &x; } };
int main() { Der d; Base* b = &d; VB* p = b->get(); printf("cov: %d\n", p == static_cast<VB*>(&d.x)); }
