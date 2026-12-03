// §6.7.2.1#13: anonymity applies recursively
struct s { struct { int a; union { struct { int b; struct { int c; }; }; int d; }; }; int e; };
int main(void)
{
  struct s x;
  x.a = 1; x.b = 2; x.c = 4; x.e = 8;
  return x.a + x.d + x.c + x.e + (x.d == x.b ? 0 : 100);
}
