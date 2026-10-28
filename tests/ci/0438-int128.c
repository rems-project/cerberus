// GNU __int128 (main returns 100 * the number of the failing group + the number of the check)
#include <stddef.h>
#include <stdint.h>
typedef __int128 i128;
typedef unsigned __int128 u128;
#define IS(e, T) _Generic((e), T: 1, default: 0)
#define CHECK(e) do { n++; if (!(e)) return n; } while (0)

// 1. spellings, size, alignment, predefined typedef names
struct s1 { char c; __int128 x; char d; };
static int specifiers(void)
{
  int n = 0;
  CHECK(IS((signed __int128)0, __int128));
  CHECK(IS((__int128 signed)0, __int128));
  CHECK(IS((__int128 unsigned)0, unsigned __int128));
  CHECK(IS((__int128_t)0, __int128));
  CHECK(IS((__uint128_t)0, unsigned __int128));
  CHECK(!IS((__int128)0, unsigned __int128));
  CHECK(!IS((__int128)0, long long));
  CHECK(sizeof(__int128) == 16 && sizeof(u128) == 16);
  CHECK(_Alignof(__int128) == 16 && _Alignof(u128) == 16);
  CHECK(sizeof(struct s1) == 48);
  CHECK(offsetof(struct s1, x) == 16);
  CHECK(__SIZEOF_INT128__ == 16);
  CHECK(_Alignof(max_align_t) >= _Alignof(__int128));
  return 0;
}

// 2. the integer promotions leave __int128 unchanged
static int promotions(void)
{
  int n = 0;
  i128 i = 1; u128 u = 1;
  CHECK(IS(+i, i128)); CHECK(IS(+u, u128)); CHECK(IS(-u, u128)); CHECK(IS(~i, i128));
  CHECK(IS(!i, int));
  CHECK(IS(i++, i128)); CHECK(IS(--u, u128));
  CHECK(IS(i << 1, i128)); CHECK(IS(1 << i, int)); CHECK(IS(u >> 2, u128));
  CHECK(IS(i < u, int)); CHECK(IS(i && u, int));
  CHECK(IS(sizeof i, __typeof__(sizeof 0)));
  return 0;
}

// 3. usual arithmetic conversions with the standard types (both operand orders)
static int usual_arithmetic(void)
{
  int n = 0;
  i128 i = 1; u128 u = 1;
  _Bool b = 1; char c = 1; signed char sc = 1; unsigned char uc = 1; short sh = 1;
  unsigned short ush = 1; int in = 1; unsigned un = 1; long l = 1; unsigned long ul = 1;
  long long ll = 1; unsigned long long ull = 1;
  float f = 1; double d = 1; long double ld = 1;
#define BOTH(x, T) CHECK(IS(i + x, T)); CHECK(IS(x + i, T))
#define BOTHU(x) CHECK(IS(u + x, u128)); CHECK(IS(x + u, u128))
  BOTH(b, i128); BOTH(c, i128); BOTH(sc, i128); BOTH(uc, i128); BOTH(sh, i128);
  BOTH(ush, i128); BOTH(in, i128); BOTH(un, i128); BOTH(l, i128); BOTH(ul, i128);
  BOTH(ll, i128); BOTH(ull, i128);
  BOTHU(b); BOTHU(c); BOTHU(sc); BOTHU(uc); BOTHU(sh); BOTHU(ush); BOTHU(in); BOTHU(un);
  BOTHU(l); BOTHU(ul); BOTHU(ll); BOTHU(ull);
  CHECK(IS(i + u, u128)); CHECK(IS(u + i, u128));
  BOTH(f, float); BOTH(d, double); BOTH(ld, long double);
  CHECK(IS(u * f, float)); CHECK(IS(d - u, double));
  CHECK(IS(ll % i, i128)); CHECK(IS(ll ^ u, u128)); CHECK(IS(in ? u : ll, u128));
  CHECK(IS(in ? i : ull, i128));
  ll += i; CHECK(IS(ll += i, long long));
  return 0;
}
#undef BOTH
#undef BOTHU

// 4. usual arithmetic conversions with the library integer types and enumerated types
enum e { A, B };
static int alias_types(void)
{
  int n = 0;
  i128 i = 1; u128 u = 1;
  size_t sz = 1; ptrdiff_t pd = 1; intmax_t im = 1; uintmax_t um = 1;
  intptr_t ip = 1; uintptr_t up = 1; int64_t i64 = 1; uint64_t u64 = 1;
  int_least8_t il8 = 1; uint_fast32_t uf32 = 1; enum e en = B;
  CHECK(IS(sz + i, i128));  CHECK(IS(i + sz, i128));
  CHECK(IS(sz + u, u128));  CHECK(IS(u + sz, u128));
  CHECK(IS(pd + i, i128));  CHECK(IS(u * pd, u128));
  CHECK(IS(im + i, i128));  CHECK(IS(i + um, i128));
  CHECK(IS(um + u, u128));  CHECK(IS(im + u, u128));
  CHECK(IS(ip + i, i128));  CHECK(IS(up | u, u128));  CHECK(IS(up + i, i128));
  CHECK(IS(i64 + i, i128)); CHECK(IS(u64 + i, i128)); CHECK(IS(u64 + u, u128));
  CHECK(IS(il8 + i, i128)); CHECK(IS(uf32 + u, u128));
  CHECK(IS(en + i, i128));  CHECK(IS(u + en, u128));
  CHECK(IS(sizeof(i128) + i, i128));
  // __int128 is not an extended integer type: intmax_t is not widened
  CHECK(sizeof(intmax_t) == 8);
  CHECK((intmax_t)(((i128)1 << 64) + 5) == 5);
  CHECK((i128)SIZE_MAX + sz == ((i128)1 << 64));
  return 0;
}

// 5. values of the conversions to and from __int128
static int conversions(void)
{
  int n = 0;
  i128 big = ((i128)1 << 100) + 7;
  u128 umax = ~(u128)0;
  // to unsigned __int128: modulo 2^128; sign extension from narrower signed types
  CHECK((u128)-1 == umax);
  CHECK((u128)(long long)-2 == umax - 1);
  CHECK((u128)(unsigned long long)-1 == ((u128)1 << 64) - 1);
  CHECK((i128)(signed char)-5 == -5);
  // to narrower types
  CHECK((unsigned long long)big == 7);
  CHECK((unsigned char)(big + 300) == 51);
  CHECK((int)(i128)-3 == -3);
  // to _Bool: the whole value is tested
  CHECK((_Bool)((i128)1 << 100) == 1);
  CHECK((_Bool)(i128)0 == 0);
  CHECK(!((i128)1 << 64) == 0);
  // comparisons after the usual arithmetic conversions
  CHECK((i128)-1 < 0ULL);
  CHECK(!(-1 < (u128)0));
  CHECK(!(-1LL < (u128)0));
  CHECK(0xffffffffffffffffULL + (i128)1 == ((i128)1 << 64));
  // floating types
  CHECK((double)((i128)1 << 100) == 0x1p100);
  CHECK((i128)0x1p100 == (i128)1 << 100);
  CHECK((i128)-2.9 == -2);
  CHECK((u128)1 + 0.5 == 1.5);
  return 0;
}

// 6. 128-bit arithmetic
static int arithmetic(void)
{
  int n = 0;
  i128 a = ((i128)0x0123456789abcdefLL << 64) | 0xfedcba9876543210ULL;
  u128 umax = ~(u128)0;
  i128 imax = (i128)(umax >> 1), imin = -imax - 1;
  CHECK((unsigned long long)(a >> 64) == 0x0123456789abcdefULL);
  CHECK((unsigned long long)a == 0xfedcba9876543210ULL);
  CHECK(umax + 1 == 0);
  CHECK((u128)0 - 1 == umax);
  CHECK(imax + imin == -1);
  CHECK((i128)0x100000000LL * 0x100000000LL == (i128)1 << 64);
  CHECK(((u128)1 << 127) / 3 * 3 + ((u128)1 << 127) % 3 == (u128)1 << 127);
  CHECK((i128)-7 / 2 == -3 && (i128)-7 % 2 == -1);
  CHECK(((i128)1 << 126) >> 126 == 1);
  CHECK((imin >> 127) == -1);
  CHECK((umax >> 127) == 1);
  CHECK((a & 0xff) == 0x10 && (a | 1) == a + 1 && (a ^ a) == 0);
  CHECK(~(u128)0 == umax && ~(i128)0 == -1);
  return 0;
}

// 7. assignment, arguments, return values, objects
struct s2 { char c; i128 x; };
static i128 g1 = ((i128)1 << 80) + 3;
static u128 arr[3] = { 1, (u128)1 << 70, 3 };
i128 twice(i128 x) { return x + x; }
u128 from_ll(long long x) { return x; }
long long to_ll(i128 x) { return x; }
static int objects_functions(void)
{
  int n = 0;
  struct s2 v = { 1, -1 };
  i128 *p = &v.x;
  CHECK(twice(g1) == ((i128)1 << 81) + 6);
  CHECK(twice(5) == 10);
  CHECK(from_ll(-1) == ~(u128)0);
  CHECK(to_ll(((i128)1 << 64) + 9) == 9);
  CHECK(*p == -1);
  *p = g1; v.x += 1;
  CHECK(v.x == ((i128)1 << 80) + 4);
  CHECK(arr[1] >> 70 == 1 && arr[0] + arr[2] == 4);
  long long ll = g1;
  CHECK(ll == 3);
  unsigned char *bytes = (unsigned char *)&g1;
  CHECK(bytes[0] == 3 && bytes[10] == 1 && bytes[15] == 0);
  return 0;
}

// 8. integer constant expressions of type __int128
_Static_assert(sizeof(__int128) == 16, "size");
_Static_assert(((i128)1 << 100) > 0, "shift");
_Static_assert((u128)-1 > ((u128)1 << 127), "modulo");
int arr2[(((i128)1 << 70) >> 68) + 1];
static i128 g2 = ((i128)1 << 100) / 3;
int sw(u128 x)
{
  switch (x) {
    case (u128)1 << 64: return 1;
    case -2: return 2;
    case 3: return 3;
    default: return 0;
  }
}
static int constant_expressions(void)
{
  int n = 0;
  CHECK(sizeof arr2 / sizeof arr2[0] == 5);
  CHECK(g2 * 3 + 1 == (i128)1 << 100);
  CHECK(sw((u128)1 << 64) == 1);
  CHECK(sw(~(u128)0 - 1) == 2);
  CHECK(sw(3) == 3);
  CHECK(sw(((u128)1 << 64) + 3) == 0);
  return 0;
}

int main(void)
{
  int (*groups[])(void) = {
    specifiers, promotions, usual_arithmetic, alias_types,
    conversions, arithmetic, objects_functions, constant_expressions
  };
  for (int k = 0; k < 8; k++) {
    int r = groups[k]();
    if (r) return 100 * (k + 1) + r;
  }
  return 0;
}
