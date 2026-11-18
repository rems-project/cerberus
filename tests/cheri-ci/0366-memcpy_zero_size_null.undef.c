#include <string.h>
int main(void)
{
  char a[4] = {1, 2, 3, 4};
  memcpy(a, NULL, 0); // UB: the pointers must still be valid
}
