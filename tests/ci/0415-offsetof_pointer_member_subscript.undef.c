#include <stddef.h>
// §7.19#3: &(t.p[1]) accesses the value of t.p, it is not an address constant (§6.6#9)
struct s { int *p; };
int main(void)
{
  return offsetof(struct s, p[1]);
}
