int main(void)
{
  const __auto_type x = 1;
  x = 2; // x has type const int
  return x;
}
