// §6.7.2.1#19 (EXAMPLE 1): the inner structure is not anonymous
struct v {
  union {
    struct { int i, j; };
    struct { long k, l; } w;
  };
  int m;
} v1;
int main(void)
{
  v1.k = 3;
  return 0;
}
