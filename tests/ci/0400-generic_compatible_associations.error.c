typedef int I;
int main(void)
{
  return _Generic(1L, int: 1, long: 2, I: 3);
}
