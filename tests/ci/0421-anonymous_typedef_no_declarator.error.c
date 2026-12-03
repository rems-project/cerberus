// §6.7.2.1#2, #13: a typedef name does not declare an anonymous structure
typedef struct { int a; } T;
struct s { T; int b; };
int main(void) { return 0; }
