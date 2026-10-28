// GNU __int128: the addition is done in __int128 (§6.3.1.8), and overflows
int main(void)
{
  __int128 max = (__int128)(~(unsigned __int128)0 >> 1);
  unsigned long long one = 1;
  return max + one != 0;
}
