// GNU __int128: floating to __int128 out of range (§6.3.1.4#1)
int main(void)
{
  double d = 1e39;
  __int128 x = d;
  return x != 0;
}
