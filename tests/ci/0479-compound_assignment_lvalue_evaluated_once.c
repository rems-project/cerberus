// C11 §6.5.16.2#3: in E1 op= E2 (and in ++E1, --E1) the lvalue E1 is evaluated only once
int x, n;
int *f(void) { n++; return &x; }
int **g(int **pp) { n++; return pp; }
int main(void)
{
  x = 6;
  *f() *= 7;  if (x != 42) return 1;
  *f() /= 5;  if (x != 8)  return 2;
  *f() %= 5;  if (x != 3)  return 3;
  *f() += 9;  if (x != 12) return 4;
  *f() -= 2;  if (x != 10) return 5;
  *f() <<= 3; if (x != 80) return 6;
  *f() >>= 2; if (x != 20) return 7;
  *f() &= 6;  if (x != 4)  return 8;
  *f() ^= 5;  if (x != 1)  return 9;
  *f() |= 6;  if (x != 7)  return 10;
  ++*f();     if (x != 8)  return 11;
  --*f();     if (x != 7)  return 12;
  if (n != 12) return 13;
  int a[3] = { 100, 200, 300 };
  int i = 0;
  a[i++] += 10; if (a[0] != 110 || i != 1) return 14;
  int *p = a;
  *p++ += 1;    if (a[0] != 111 || p != &a[1]) return 15;
  *g(&p) += 1;  if (p != &a[2]) return 16;
  *g(&p) -= 2;  if (p != &a[0]) return 17;
  if (n != 14) return 18;
  // the value is the one stored, after conversion to the type of E1
  unsigned char c = 200;
  int r = (c += 100); if (r != 44 || c != 44) return 19;
  return 0;
}
