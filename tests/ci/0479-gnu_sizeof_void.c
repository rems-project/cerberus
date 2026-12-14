// GNU extension: the size of void is 1 (gnu11 and gnu23 profiles)
void f(void);
_Static_assert(sizeof(void) == 1, "");
int main(void)
{
  void *p = 0;
  char a[sizeof(void)];
  int r = 0;
  r |= (sizeof(void) != 1) << 0;
  r |= (sizeof(const void) != 1) << 1;
  r |= (sizeof(*p) != 1) << 2;
  r |= (sizeof(f()) != 1) << 3;
  r |= (sizeof a != 1) << 4;
  return r;
}
