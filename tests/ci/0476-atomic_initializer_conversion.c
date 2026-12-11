// C11 §6.7.9#11: the initializer of an object of atomic type is converted as if by
// assignment (to the non-atomic version of the type)
int x;
_Atomic(_Bool) gb = 2;
_Atomic(unsigned char) gc = 300;
_Atomic(int) gi = 2.9;
_Atomic(int *) gp = 0;
_Atomic(double) gd = 3;
int main(void)
{
  _Atomic(_Bool) b = 2;
  _Atomic(unsigned char) c = 300;
  _Atomic(int) i = 2.9;
  _Atomic(int *) p = 0;
  _Atomic(double) d = 3;
  _Atomic(_Bool) bp = &x;
  static _Atomic(unsigned char) sc = 300;
  int r = 0;
  r |= !(gb == 1) << 0;
  r |= !(gc == 44) << 1;
  r |= !(gi == 2) << 2;
  r |= !(gp == 0) << 3;
  r |= !(gd == 3.0) << 4;
  r |= !(b == 1) << 5;
  r |= !(c == 44) << 6;
  r |= !(i == 2) << 7;
  r |= !(p == 0) << 8;
  r |= !(d == 3.0) << 9;
  r |= !(bp == 1) << 10;
  r |= !(sc == 44) << 11;
  return r;
}
