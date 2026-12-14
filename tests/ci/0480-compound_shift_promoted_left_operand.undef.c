// C11 §6.5.7#3: the type of the result of a shift is that of the promoted left operand
// (int here, whose width is less than 40), also in a compound assignment
int main(void)
{
  int a = 1;
  long long b = 40;
  a <<= b;
  return a;
}
