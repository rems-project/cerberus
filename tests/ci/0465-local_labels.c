// GNU local labels: __label__ (main returns the number of the first failing check)
#define CHECK(e) do { n++; if (!(e)) return n; } while (0)
typedef int T;

int basic(void) { int r = 0; { __label__ l; goto l; r = 5; l: r++; } return r; }
// a label of the function and a local label with the same name are different labels
int outer(void) { int r = 0; goto l; { __label__ l; goto l; r += 10; l: r++; } l: r += 100; return r; }
// a nested block can declare the name again
int shadow(void)
{
  int r = 0;
  { __label__ l; { __label__ l; goto l; r += 10; l: r++; } goto l; r += 20; l: r += 2; }
  return r;
}
// used from, and defined in, a nested block
int nested_use(void) { int r = 0; { __label__ l; { goto l; } r = 9; l: r++; } return r; }
int nested_def(void) { int r = 0; { __label__ l; { l: r++; } if (r < 3) goto l; } return r; }
// several declarations, the name of a typedef
int several(void) { { __label__ a; __label__ b, T; goto T; a: b: T: ; } return 0; }
// the outermost block of a function
int body(void) { __label__ l; goto l; l: return 7; }
// used from a statement expression nested in the block
int from_stmt_expr(void) { int r = 0; { __label__ l; r = ({ goto l; 1; }); l: r += 2; } return r; }
// with the address of a label
int address(void) { { __label__ l; void *p = &&l; (void)p; goto l; l: ; } return 0; }

int main(void)
{
  int n = 0;
  CHECK(basic() == 1);
  CHECK(outer() == 100);
  CHECK(shadow() == 3);
  CHECK(nested_use() == 1);
  CHECK(nested_def() == 3);
  CHECK(several() == 0);
  CHECK(body() == 7);
  CHECK(from_stmt_expr() == 2);
  CHECK(address() == 0);
  return 0;
}
