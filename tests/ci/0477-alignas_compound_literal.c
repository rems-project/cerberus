// C17 §6.7.5#2, sentence 1: an alignment specifier is allowed in the type name of
// a compound literal; the unnamed object has the specified alignment
#include <stdint.h>
char *g = (_Alignas(16) char[3]){ 1, 2, 3 };
int main(void)
{
  int *p = &(_Alignas(16) int){ 3 };
  char *q = &(_Alignas(long long) char){ 7 };
  int r = 0;
  r |= ((uintptr_t)g % 16 != 0) << 0;
  r |= (g[2] != 3) << 1;
  r |= ((uintptr_t)p % 16 != 0) << 2;
  r |= (*p != 3) << 3;
  r |= ((uintptr_t)q % _Alignof(long long) != 0) << 4;
  r |= (*q != 7) << 5;
  return r;
}
