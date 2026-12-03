// GNU __auto_type (main returns the number of the first failing check)
#define IS(e, T) _Generic((e), T: 1, default: 0)
#define CHECK(e) do { n++; if (!(e)) return n; } while (0)
#define max(a, b) ({ __auto_type _a = (a); __auto_type _b = (b); _a > _b ? _a : _b; })

struct s { int a; char b; };
int calls;
int f(void) { return ++calls; }
__auto_type g = 3UL; // file scope: a constant initializer
static __auto_type h = "ab";

int main(void)
{
  int n = 0;
  // the type is the one of the initializer, after the lvalue, array and function conversions
  const int ci = 1; int arr[3] = { 1, 2, 3 }; _Atomic int at = 4; struct s st = { 5, 'b' };
  __auto_type a = 1;       CHECK(IS(&a, int *));
  __auto_type b = 1.5f;    CHECK(IS(&b, float *));
  __auto_type c = 'c';     CHECK(IS(&c, int *));
  __auto_type d = ci;      CHECK(IS(&d, int *)); d = 2; // not const
  __auto_type e = arr;     CHECK(IS(&e, int **) && e[2] == 3);
  __auto_type p = &arr;    CHECK(IS(p, int (*)[3]) && (*p)[1] == 2);
  __auto_type q = f;       CHECK(IS(&q, int (**)(void)));
  __auto_type r = at;      CHECK(IS(&r, int *) && r == 4);
  __auto_type t = st;      CHECK(IS(&t, struct s *) && t.a == 5 && t.b == 'b');
  __auto_type u = "xyz";   CHECK(IS(&u, char **) && u[1] == 'y');
  __auto_type v = 1ULL << 40; CHECK(IS(&v, unsigned long long *));
  __auto_type w = (_Bool)1;   CHECK(IS(&w, _Bool *));
  CHECK(IS(&g, unsigned long *) && g == 3);
  CHECK(IS(&h, char **) && h[0] == 'a');
  // qualifiers and storage-class specifiers of the declaration are kept
  const __auto_type k = 1;    CHECK(IS(&k, const int *));
  volatile __auto_type l = 2; CHECK(IS(&l, volatile int *));
  static __auto_type m = 7;   CHECK(IS(&m, int *) && m == 7);
  register __auto_type reg = 8L; CHECK(reg == 8);
  // the initializer is evaluated once
  __auto_type once = f();     CHECK(calls == 1 && once == 1);
  // "the name of the variable is not in scope until after the initializer"
  { __auto_type a = a + 1; CHECK(a == 2); }
  // statement expressions, for loops, tags declared in the initializer
  int x = 3, y = 9;
  CHECK(max(x, y) == 9 && max(max(x, 4), 2) == 4);
  int sum = 0;
  for (__auto_type i = 0; i < 4; i++) sum += i;
  CHECK(sum == 6);
  __auto_type sz = sizeof(struct tg { int a; });
  struct tg tv; tv.a = (int)sz;
  CHECK(tv.a == sizeof(int));
  return 0;
}
