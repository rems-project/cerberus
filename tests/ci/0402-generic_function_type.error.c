int main(void)
{
  return _Generic(1, int: 1, int (void): 2);
}
