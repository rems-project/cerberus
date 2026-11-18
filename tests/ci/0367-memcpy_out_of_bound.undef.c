#include <string.h>
int main(void)
{
  char a[2] = {1, 2};
  char b[4];
  memcpy(b, a, 4); // UB: reads beyond the end of a
}
