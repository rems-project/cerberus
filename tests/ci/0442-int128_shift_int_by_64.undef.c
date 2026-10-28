// GNU __int128: the width is the one of the promoted left operand (§6.5.7#3)
int main(void)
{
  __int128 w = 64;
  return (1 << w) != 0;
}
