// other uses of a function designator whose type has no prototype
int f();
int (*gp)() = f;
int (*gq)() = &f;
int apply(int h(), int (*k)(), int x) { return h(x) + (*k)(x); }
int main(void)
{
  int (*p)(int) = f;
  int c = 0;
  return apply(f, &f, 1) + gp(2) + gq(3) + p(4) + (c ? f : p)(5) + (gp == f); // 2+2+3+4+5+1
}
int f(int x) { return x; }
