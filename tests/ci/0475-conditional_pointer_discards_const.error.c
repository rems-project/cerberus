// C11 §6.5.15#6: the result is a pointer to const int
int *ip;
const int *c_ip;
int main(void)
{
  int *r = 0 ? ip : c_ip;
  return r == 0;
}
