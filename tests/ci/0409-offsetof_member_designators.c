#include <stddef.h>
// offsetof() with nested members and constant array indices (§7.19#3)
struct in { char c; long l; short h[3]; };
struct s { char c; struct in i[2]; union { int a; char b[5]; } u; int m[2][3]; int f[]; };
enum { N = 1 };
int main(void)
{
  int r = 0;
  if (offsetof(struct s, i[1].h[2]) != offsetof(struct s, i) + sizeof(struct in) + offsetof(struct in, h) + 2 * sizeof(short))
    r += 1;
  if (offsetof(struct s, u.b[4]) != offsetof(struct s, u) + 4)
    r += 2;
  if (offsetof(struct s, m[N][1 + 1]) != offsetof(struct s, m) + 5 * sizeof(int))
    r += 4;
  // flexible array member, and one past the end of an array
  if (offsetof(struct s, f[3]) != sizeof(struct s) + 3 * sizeof(int))
    r += 8;
  if (offsetof(struct in, h[3]) != offsetof(struct in, h) + sizeof(short[3]))
    r += 16;
  return r;
}
