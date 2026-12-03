// §6.7.2.1#19 (EXAMPLE 1): the valid accesses
struct v {
  union {                    // anonymous union
    struct { int i, j; };    // anonymous structure
    struct { long k, l; } w;
  };
  int m;
} v1;
int main(void)
{
  v1.i = 2;     // valid
  v1.w.k = 5;   // valid
  return (int)v1.w.k + 2;
}
