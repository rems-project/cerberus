// §6.7.2.1#3: an anonymous structure with a flexible array member
struct s { int n; struct { int i; int a[]; }; };
int main(void) { return 0; }
