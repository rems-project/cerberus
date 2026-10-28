// GNU __int128: __int128 is not an extended integer type: no constant has this type (§6.4.4.1#6)
int main(void)
{
  __int128 x = 18446744073709551616;
  return x != 0;
}
