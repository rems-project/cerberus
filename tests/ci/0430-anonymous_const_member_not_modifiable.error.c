// §6.3.2.1#1: a const member of an anonymous structure, not a modifiable lvalue
struct s { struct { const int a; }; int b; };
int main(void)
{
  struct s x = { 1, 2 }, y = { 3, 4 };
  x = y;
  return 0;
}
