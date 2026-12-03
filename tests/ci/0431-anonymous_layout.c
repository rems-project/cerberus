#include <stddef.h>
// §6.7.2.1#13, #15: an anonymous structure keeps its layout
struct n { char c; struct { int i; char d; } m; char e; };  // same, with a named member
struct s { char c; struct { int i; char d; }; char e; };
int main(void)
{
  return sizeof(struct s) == sizeof(struct n)
      && offsetof(struct s, i) == offsetof(struct n, m.i)
      && offsetof(struct s, d) == offsetof(struct n, m.d)
      && offsetof(struct s, e) == offsetof(struct n, e)
      && _Alignof(struct s) == _Alignof(struct n);
}
