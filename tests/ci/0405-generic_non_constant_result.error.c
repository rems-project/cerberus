int main(void)
{
  int x = 1;
  switch (x) {
    case _Generic(1, int: x, default: 2):
      return 0;
  }
  return 1;
}
