// C11 §6.5.15#6: the result type of ?: on pointers has the qualifiers of both referenced
// types (the table of §6.5.15#8, in both orders)
#define IS(e, T) _Generic((e), T: 1, default: 0)
const void *c_vp;
void *vp;
const int *c_ip;
volatile int *v_ip;
int *ip;
const char *c_cp;
int *const *pc;
int **p;
int main(void)
{
  int r = 0;
  r |= !IS(1 ? c_vp : c_ip, const void *) << 0;
  r |= !IS(1 ? c_ip : c_vp, const void *) << 1;
  r |= !IS(1 ? v_ip : 0, volatile int *) << 2;
  r |= !IS(1 ? 0 : v_ip, volatile int *) << 3;
  r |= !IS(1 ? c_ip : v_ip, const volatile int *) << 4;
  r |= !IS(1 ? v_ip : c_ip, const volatile int *) << 5;
  r |= !IS(1 ? vp : c_cp, const void *) << 6;
  r |= !IS(1 ? c_cp : vp, const void *) << 7;
  r |= !IS(1 ? ip : c_ip, const int *) << 8;
  r |= !IS(1 ? c_ip : ip, const int *) << 9;
  r |= !IS(1 ? vp : ip, void *) << 10;
  r |= !IS(1 ? ip : vp, void *) << 11;
  r |= !IS(1 ? p : pc, int *const *) << 12;
  r |= !IS(1 ? pc : p, int *const *) << 13;
  return r;
}
