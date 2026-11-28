int f(void);
int f(); // the composite type has the prototype
int main(void)
{
  return f(1);
}
int f(void) { return 0; }
