// §6.5.2.3#3: member of an anonymous structure of a structure rvalue
struct s { int a; union { struct { int b; int c; }; long long l; }; };
struct s f(void) { struct s x; x.a = 2; x.b = 3; x.c = 4; return x; }
int main(void) { return f().a + f().b + f().c; }
