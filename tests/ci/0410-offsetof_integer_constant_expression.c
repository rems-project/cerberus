#include <stddef.h>
// offsetof() is an integer constant expression (§7.19#3), also with a designator
struct s { char c; int a[4]; struct { int x, y; } p; };
enum { E = offsetof(struct s, a[1]) };
static char buf[offsetof(struct s, p.y)];
size_t g = offsetof(struct s, a[3]);
_Static_assert(offsetof(struct s, a[0]) == offsetof(struct s, a), "");
int main(void)
{
  switch (E) {
    case offsetof(struct s, a) + sizeof(int):
      return (sizeof buf != offsetof(struct s, p) + sizeof(int))
           + (g != offsetof(struct s, a) + 3 * sizeof(int));
  }
  return 4;
}
