struct s { const int arr[2]; };
int main(void)
{
  struct s x = { { 1, 2 } }, y = { { 3, 4 } };
  x = y; // the elements of arr are const-qualified
  return 0;
}
