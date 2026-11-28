int f() { return f(1); } // UB: inside its definition f has no prototype
int main(void) { return f(); }
