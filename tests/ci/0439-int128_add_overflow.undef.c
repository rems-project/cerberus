// GNU __int128: signed overflow (§6.5#5)
int main(void)
{
  __int128 max = (__int128)(~(unsigned __int128)0 >> 1);
  return max + 1 != 0;
}
