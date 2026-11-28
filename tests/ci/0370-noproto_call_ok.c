// calls through a type without prototype (§6.5.2.2#6): default argument promotions
struct s { int a, b; };
int f();
int g();
int h() { return 1; }
int main(void)
{
  char c = 2; short s = 3; float x = 4.0f; int i = 5;
  struct s v = { 6, 7 };
  int (*p)() = g;
  return f(c, s, x) + p(&i, v) + h(); // 9 + 18 + 1
}
int f(int a, int b, double d) { return a + b + (int)d; }
int g(int *q, struct s v) { return *q + v.a + v.b; }
