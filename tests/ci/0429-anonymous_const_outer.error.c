// §6.5.2.3#3: the qualifiers of the structure apply through an anonymous member
struct s { struct { int a; }; };
int main(void)
{
  const struct s x = { 1 };
  x.a = 2;
  return 0;
}
