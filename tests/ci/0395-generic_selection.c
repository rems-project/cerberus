// generic selections (§6.5.1.1): the controlling expression is not evaluated, and its type is
// taken after the lvalue, array and function conversions
int f(void) { return 0; }
int main(void)
{
  const int c = 1; long l = 2; int a[2]; int n = 0;
  int r = 0;
  r += _Generic(1, int: 1, long: 2, default: 3);
  r += _Generic(l, int: 1, long: 2, default: 3) * 10;
  r += _Generic(1.0f, int: 1, long: 2, default: 3) * 100;
  r += _Generic(c, int: 1, const int: 2) * 1000;        // lvalue conversion: int
  r += _Generic(a, int *: 1, int[2]: 2) * 10000;        // array to pointer
  r += _Generic(f, int (*)(void): 1, default: 2) * 100000;
  r += _Generic(n++, int: _Generic(l, long: 1, default: 2), default: 3) * 1000000;
  return (r == 1111321 && n == 0) ? 0 : 1;
}
