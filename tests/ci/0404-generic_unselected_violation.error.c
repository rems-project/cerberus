int main(void)
{
  return _Generic(1, int: 1, long: *2); // the other associations are still typed
}
