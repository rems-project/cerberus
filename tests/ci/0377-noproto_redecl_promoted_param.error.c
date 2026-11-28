int f();
int f(char c); // char is not compatible with its promoted type (§6.7.6.3#15)
int main(void) { return 0; }
