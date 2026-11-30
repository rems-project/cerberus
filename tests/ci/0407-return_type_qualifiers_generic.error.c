// C17 §6.7.6.3#5 (DR 423): both associations name the same type
const int f(void);
int main(void)
{
  return _Generic(f, int (*)(void): 1, const int (*)(void): 2);
}
