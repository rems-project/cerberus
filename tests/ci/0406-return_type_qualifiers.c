// C17 §6.7.6.3#5 (DR 423): the return type of a function type is unqualified
typedef const int CI;
const int f(void);
int f(void);
volatile int f(void) { return 1; }
CI g(void) { return 2; }
int main(void)
{
  int (*p)(void) = g;
  const int (*q)(void) = f;
  p = q;
  return f() + g() + p() + q();
}
