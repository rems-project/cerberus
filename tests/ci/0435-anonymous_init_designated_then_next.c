// §6.7.9#17: initialization continues after the designated member
struct s { int a; struct { int b; int c; }; int d; };
int main(void)
{
  struct s x = { .b = 2, 3, 4 };
  return x.a + x.b + x.c + x.d;
}
