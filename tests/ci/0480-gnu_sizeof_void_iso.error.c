// C11 §6.5.3.4#1: sizeof shall not be applied to an incomplete type
int main(void)
{
  return sizeof(void);
}
