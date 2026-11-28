int f();
int main(void)
{
  return f(1.5); // UB: double is not compatible with the type of the parameter
}
int f(int x) { return x; }
