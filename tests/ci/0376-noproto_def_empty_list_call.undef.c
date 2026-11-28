int f() { return 0; } // no parameters, but not a prototype
int main(void)
{
  return f(1); // UB
}
