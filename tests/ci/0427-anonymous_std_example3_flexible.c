// §6.7.2.1#26 (EXAMPLE 3): flexible array member after an anonymous structure
struct s {
  struct { int i; };
  int a[];
};
int main(void) { return (int)sizeof(struct s); }
