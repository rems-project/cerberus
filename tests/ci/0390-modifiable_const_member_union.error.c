union u { int a; const long b; };
int main(void)
{
  union u x, y;
  x.a = 1;
  y.a = 2;
  x = y; // not a modifiable lvalue: x has a const-qualified member
  return 0;
}
