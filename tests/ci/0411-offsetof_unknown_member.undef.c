#include <stddef.h>
// §7.19#3 (J.2): invalid right operand of the . operator
struct in { int x; };
struct s { int a; struct in i; };
int main(void)
{
  return offsetof(struct s, i.y);
}
