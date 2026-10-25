// not a keyword in the ISO profiles (this test is run without --std=gnu11)
int main(void)
{
  int __label__ = 3;
  return __label__ - 3;
}
