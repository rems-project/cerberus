int f(unsigned int x) { return (int)x; }
int main(void)
{
  int (*p)() = (int (*)())f;
  return p(1); // UB: int is not compatible with unsigned int (f has a prototype)
}
