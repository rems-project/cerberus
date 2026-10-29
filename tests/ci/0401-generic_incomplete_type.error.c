struct s;
int main(void)
{
  return _Generic(1, int: 1, struct s: 2);
}
