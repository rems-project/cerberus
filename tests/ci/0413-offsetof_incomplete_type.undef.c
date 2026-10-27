#include <stddef.h>
// §7.19#3 (J.2): incomplete type
struct s;
int main(void)
{
  return offsetof(struct s, a);
}
