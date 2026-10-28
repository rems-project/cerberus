// GNU __int128: quotient not representable (§6.5.5#6)
int main(void)
{
  __int128 min = -(__int128)(~(unsigned __int128)0 >> 1) - 1;
  __int128 m1 = -1;
  return min / m1 != 0;
}
