int main(void)
{
  int i = 0;
  __auto_type *p = &i; // "whose declarator must just be an identifier"
  return *p;
}
