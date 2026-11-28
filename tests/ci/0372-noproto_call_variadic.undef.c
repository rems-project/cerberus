int f(int x, ...) { return x; }
int main(void)
{
  int (*p)() = (int (*)())f;
  return p(1); // UB: f is defined with a prototype that ends with an ellipsis
}
