int main(void)
{
  __auto_type y = y; // "the name of the variable is not in scope until after the initializer"
  return y;
}
