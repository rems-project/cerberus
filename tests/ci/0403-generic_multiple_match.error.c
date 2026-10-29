int f();
int main(void)
{
  // the two types are not compatible with each other, but both are with `int (*)()`
  return _Generic(f, int (*)(int): 1, int (*)(double): 2);
}
