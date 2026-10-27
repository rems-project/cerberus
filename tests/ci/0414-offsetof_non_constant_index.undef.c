#include <stddef.h>
// §7.19#3: &(t.a[i]) is not an address constant (§6.6#9)
struct s { char c; int a[4]; };
int main(void)
{
  int i = 2;
  return offsetof(struct s, a[i]);
}
