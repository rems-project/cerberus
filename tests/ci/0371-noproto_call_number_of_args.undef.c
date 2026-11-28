int f();
int main(void)
{
  return f(1, 2); // UB: f has one parameter (no constraint: no prototype is visible here)
}
int f(int x) { return x; }
