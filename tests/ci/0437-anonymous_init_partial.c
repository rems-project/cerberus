// §6.7.9#21: the remainder is initialized as with static storage duration
struct s { int a; struct { int b; int *p; }; int e; };
int main(void)
{
  struct s x = { 1 };
  struct s y = { .b = 2 };
  return x.a == 1 && x.b == 0 && x.p == 0 && x.e == 0 && y.a == 0 && y.b == 2 && y.p == 0 && y.e == 0;
}
