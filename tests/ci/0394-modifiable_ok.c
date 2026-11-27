// modifiable lvalues of structure and union types (no const-qualified member)
struct in { int k; };
struct s { int a; int arr[2]; struct in i[2]; int * const *pp; const int *q; };
union u { int a; struct in i; };
struct c { int a; const int b; };
struct s x, y;
int main(void)
{
  union u v, w;
  struct c z = { 1, 2 };
  y.arr[1] = 8;
  y.i[1].k = 10;
  v.a = 1;
  w.a = 2;
  x = y;
  v = w;
  z.a = 3; // the member a is modifiable, even though z is not
  return x.arr[1] + x.i[1].k + v.a + z.a; // 8 + 10 + 2 + 3
}
