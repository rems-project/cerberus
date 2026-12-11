// an alignment specifier is not allowed in a type name (other than the one of a
// compound literal)
int main(void)
{
  return (int)sizeof(_Alignas(8) int) - 4;
}
