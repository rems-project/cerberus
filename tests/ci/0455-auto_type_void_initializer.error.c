void f(void) { }
int main(void)
{
  __auto_type x = f(); // an object of type void
  return 0;
}
