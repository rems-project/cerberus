// §6.7.2.1#8: named members only via anonymous structures and unions
struct s { union { struct { int a; int b; }; }; };
int main(void)
{
  struct s x;
  x.a = 3; x.b = 5;
  return x.a + x.b;
}
