// §6.7.2.1#13: a structure with no tag but with a declarator is a named member
struct s { struct { int a; } m; int b; };
int main(void)
{
  struct s x;
  x.a = 1;
  return 0;
}
