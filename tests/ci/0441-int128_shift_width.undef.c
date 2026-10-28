// GNU __int128: shift by the width of the type (§6.5.7#3)
int main(void)
{
  unsigned __int128 x = 1;
  int w = 128;
  return (x << w) != 0;
}
