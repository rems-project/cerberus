#include <stddef.h>
// §7.19#3 (J.2): member of a named (not anonymous) inner structure
struct s { int a; struct { int b; } m; };
int main(void) { return (int)offsetof(struct s, b); }
