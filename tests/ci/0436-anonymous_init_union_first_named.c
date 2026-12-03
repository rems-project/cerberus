// §6.7.9#17: the first named member of an anonymous union is initialized
struct s { union { int i; char c[4]; }; int d; };
int main(void)
{
  struct s x = { 5, 2 };
  return x.i + x.d;
}
