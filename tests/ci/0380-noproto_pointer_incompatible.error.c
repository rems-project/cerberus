int g(char c) { return c; }
int main(void)
{
  int (*p)() = g; // `int ()` and `int (char)` are not compatible
  return 0;
}
