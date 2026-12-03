// §6.7.2.1#13, §6.7.3#1: an _Atomic-qualified structure with no tag is anonymous
struct s { _Atomic struct { int a; }; int b; };
int main(void)
{
  struct s x;
  x.b = 4;
  return (int)(sizeof x.a / sizeof(int)) * x.b;  // x.a is not evaluated
}
