#include <string.h>
int main(void)
{
  char *p;
  char b[4];
  {
    char a[4] = {1, 2, 3, 4};
    p = a;
  }
  memcpy(b, p, 4); // UB: the lifetime of a has ended
}
