// Returns the line of the first failing check, 0 if none.
#include <string.h>
#define TEST(e, v) if ((e) != (v)) return __LINE__;

union u { int i; float f; };

int main(void)
{
  char a[4] = {1, 2, 3, 4};
  char b[4];
  int x = 7;
  int *p = &x, *q;
  union u u1, u2;

  TEST(memcpy(b, a, sizeof a) == b, 1)
  TEST(b[0] + b[3], 5)
  memcpy(a + 2, a, 2);      // adjacent regions
  TEST(a[2] + a[3], 3)
  memcpy(a, a, 0);         // zero size: no overlap
  memcpy(b + 4, a + 4, 0); // one-past pointers are valid
  TEST(a[0], 1)
  memcpy(&q, &p, sizeof p);
  TEST(*q, 7)
  u1.i = 5; u2.f = 1.0f;
  memcpy(&u2, &u1, sizeof u1);
  TEST(u2.i, 5)
}
