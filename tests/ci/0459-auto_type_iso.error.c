// not a keyword in the ISO profiles (this test is run without --std=gnu11)
int main(void)
{
  __auto_type x = 1;
  return x;
}
