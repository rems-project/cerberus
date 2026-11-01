// GNU attributes (https://gcc.gnu.org/onlinedocs/gcc/Attribute-Syntax.html): one instance
// of each syntactic position where they are accepted. They are parsed and discarded.

// 1. before the declaration specifiers: declaration, function definition, parameter
__attribute__((unused)) static int a1;
__attribute__((noinline)) static int f1(__attribute__((unused)) int p) { return p; }

// 2. after a declaration specifier: 'typedef', a type specifier, the '}' of a struct
typedef __attribute__((aligned(8))) int T2;
static int __attribute__((unused)) a2;
struct S2 { char c; int i; } __attribute__((packed));

// 3. after the declarator and asm label of an init-declarator
static int a3 __asm__("a3_label") __attribute__((unused)) = 3;

// 4. before an init-declarator other than the first
static int a4, __attribute__((unused)) b4;

// 5. after 'struct', 'union', 'enum'
struct __attribute__((packed)) S5 { char c; int i; };
union __attribute__((transparent_union)) U5 { int *ip; const int *cip; };
enum __attribute__((packed)) E5 { E5A };

// 6. after an enumeration constant
enum E6 { E6A __attribute__((deprecated)) = 1 };

struct S7 {
  // 7. before the specifier-qualifier list of a member declaration
  __attribute__((aligned(8))) int m7;
  // 8. after a member declarator
  int m8 __attribute__((aligned(8)));
};

// 9. at the start of a parenthesised declarator, and abstract declarator
static int (__attribute__((unused)) a10);
static unsigned long s10 = sizeof (int (__attribute__((unused)) *));

// 10. among the type qualifiers of a pointer declarator, and of an array declarator
static int * __attribute__((unused)) const p11;
static void f11(int arr[const __attribute__((unused)) 2]);

// 11. after a parameter's declarator, and abstract declarator
static void f12(int p __attribute__((unused)), int [] __attribute__((unused)));
static void f12(int p, int q[]) { }

// 12. before the specifier-qualifier list of a type name
static unsigned long s13 = sizeof (__attribute__((unused)) int);

static int g15(int p)
{
  switch (p) {
  case 0:
    p++;
    // 13. attribute statement
    __attribute__((fallthrough));
  default:
    break;
  }
  // 14. after the colon of a label
lab16: __attribute__((unused));
  // 15. before 'return'
  __attribute__((musttail)) return f1(p);
}

// 16. only attributes in the parentheses of a function declarator (they are ignored)
static int f16b(__attribute__((unused)));
static unsigned long s16 = sizeof (int (*)(__attribute__((unused))));

// 17. after a type specifier, GNU attributes followed by C23 attributes
static int __attribute__((unused)) [[maybe_unused]] a17;
struct S17 { char c; } __attribute__((packed)) [[maybe_unused]] v17;

// several attribute specifiers, empty attributes, attributes with arguments, keywords as
// attribute names, the alternative spelling of the keyword
static int a16 __attribute__(()) __attribute__((,unused,)) __attribute((aligned(4), section("a" "b")));
static int f16(int, const char *, ...) __attribute__((const, format(printf, 2, 3)));
static int k16 __attribute__((__int128, __auto_type, static, long));
static int f16(int x, const char *s, ...) { return x; }

int main(void)
{
  int a[2] = { 0, 0 };
  f12(0, a);
  return g15(0) - 1 + f16(a1 + a2 + a3 - 3 + a4 + b4 + a10 + (p11 != 0) + a16 + a17 + v17.c + k16, "") + !(s10 && s13 && s16);
}
