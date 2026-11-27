struct s { int a; int * const p; };
int main(void)
{
  struct s x = { 1, 0 }, y = { 2, 0 };
  x = y; // the member p is const-qualified
  return 0;
}
