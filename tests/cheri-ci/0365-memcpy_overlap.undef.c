#include <string.h>
int main(void)
{
  char a[4] = {1, 2, 3, 4};
  memcpy(a + 1, a, 2); // UB: overlapping regions
}
