int f(void) { return 1; }
__auto_type g = f(); // STD §6.7.9#4
int main(void)
{
  return g;
}
