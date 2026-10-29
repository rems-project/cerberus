// a generic selection is a constant expression if its result expression is one
enum e { A = _Generic(1, int: 4, default: 5) };
int a[_Generic(1L, long: 3, default: 1)];
int g = _Generic('a', int: 7, default: 8);
_Static_assert(_Generic(1 + 1L, long: 1, default: 0), "long");
int main(void)
{
  int x = 2;
  switch (x) {
    case _Generic(x, int: 2, default: 3): // x is not evaluated
      return (A == 4 && sizeof a == 3 * sizeof(int) && g == 7) ? 0 : 1;
    default:
      return 2;
  }
}
