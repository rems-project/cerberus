// GNU __int128: __uint128_t is unsigned __int128
int main(void)
{
  return _Generic((unsigned __int128)0, unsigned __int128: 1, __uint128_t: 2);
}
