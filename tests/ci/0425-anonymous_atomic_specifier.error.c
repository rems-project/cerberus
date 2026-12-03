// §6.7.2.4#4, §6.7.2.1#2: an atomic type specifier is not a structure specifier
struct s { _Atomic(struct { int a; }); int b; };
int main(void) { return 0; }
