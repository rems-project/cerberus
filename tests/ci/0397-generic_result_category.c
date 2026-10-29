// the generic selection is an lvalue or a function designator if its result expression is
// (§6.5.1.1#4)
int arr[10];
int f(int x) { return x + 1; }
int main(void)
{
  int x = 0;
  _Generic(0, int: x, default: arr[0]) = 5;
  int (*p)[10] = &_Generic(0, int: arr);
  return x + (int)(sizeof _Generic(0, int: arr) / sizeof(int)) + _Generic(0, int: f)(1)
       + (p == &arr); // 5 + 10 + 2 + 1
}
