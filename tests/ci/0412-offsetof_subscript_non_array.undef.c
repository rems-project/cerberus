#include <stddef.h>
// §7.19#3 (J.2): the designator is not valid for the type
struct s { int a; int b[2]; };
int main(void)
{
  return offsetof(struct s, a[0]);
}
