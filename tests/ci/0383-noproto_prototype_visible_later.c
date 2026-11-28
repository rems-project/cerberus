int f();
int before(void) { return f(3.9); } // not executed (it would be UB)
int f(int x);
int after(void) { return f(3.9); }  // the argument is converted to int
int main(void) { return after(); }
int f(int x) { return x; }
