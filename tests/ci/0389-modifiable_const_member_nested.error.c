struct in { const char c; };
struct s { int a; struct in i[2]; };
struct s x, y;
int main(void)
{
  x = y; // const-qualified member of an element of a member
  return 0;
}
