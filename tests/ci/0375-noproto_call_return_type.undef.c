long f(int x) { return x; }
int main(void)
{
  int (*p)() = (int (*)())f;
  return p(1); // UB: the return types are not compatible (§6.5.2.2#9)
}
