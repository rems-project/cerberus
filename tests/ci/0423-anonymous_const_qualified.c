// §6.7.2.1#13: a const-qualified anonymous structure
struct s { const struct { int a; }; int b; };
int main(void)
{
  struct s x = { 1, 2 };
  return x.a + x.b;
}
