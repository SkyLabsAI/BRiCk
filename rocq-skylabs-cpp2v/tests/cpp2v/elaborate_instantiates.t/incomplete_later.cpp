#include <vector>
template <bool> class NodeTemplate;
typedef NodeTemplate<true> Node;
class Sequence {
 public:
  Sequence() = default;
  Sequence(const Sequence& seq);
  ~Sequence();
  Sequence& operator=(const Sequence& y);
 private:
  std::vector<Node> d_seq;
};
template <bool b> class NodeTemplate { int x; };
int f(const Sequence&) { return 0; }
