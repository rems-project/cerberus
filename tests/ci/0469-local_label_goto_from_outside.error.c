int main(void)
{
  goto l; // the label of the block is not in scope
  {
    __label__ l;
    l: ;
  }
  return 0;
}
