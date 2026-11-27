struct s { int n; const int fam[]; };
int main(void)
{
  struct s x = { 1 }, y = { 2 };
  x = y;
  return 0;
}
