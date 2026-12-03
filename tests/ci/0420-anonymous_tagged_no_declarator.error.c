// §6.7.2.1#2, #13: a structure specifier with a tag is not anonymous
struct s { struct t { int a; }; int b; };
int main(void) { return 0; }
