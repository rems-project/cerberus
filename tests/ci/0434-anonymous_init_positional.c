// §6.7.9#17, #20: initializers in declaration order, with and without braces
struct s { int a; struct { int b; int c; }; int d; };
int main(void)
{
  struct s x = { 1, 2, 3, 4 };
  struct s y = { 1, { 2, 3 }, 4 };
  return x.a + x.b + x.c + x.d + y.a + y.b + y.c + y.d;
}
