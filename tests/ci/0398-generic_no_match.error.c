int main(void)
{
  return _Generic(1.0, int: 1, long: 2);
}
