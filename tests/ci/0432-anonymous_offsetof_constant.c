#include <stddef.h>
// §7.19#3: offsetof through anonymous members is an integer constant expression
struct s { int a; struct { int b; union { int c; char d[4]; }; }; };
_Static_assert(offsetof(struct s, c) == 2 * sizeof(int), "offset of c");
int arr[offsetof(struct s, d[3]) - 3];
int main(void) { return (int)(sizeof arr / sizeof arr[0]); }
