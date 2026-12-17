namespace n {
// libstdc++ declares <<std::terminate>> in this way.
inline void unused() {
    void function() noexcept;
    extern int variable;
    function();
}
void function() noexcept;
extern int variable;
} // namespace n
