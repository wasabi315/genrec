# GenRec

General recursion library compatible with `agda2hs`.

This library provides a domain-specific language that lets you:

- write general recursive functions without convincing the termination checker up front
- prove termination after the fact

The DSL compiles to plain recursion in Haskell. No runtime cost.

Browse the [highlighted Agda source](https://wasabi315.github.io/genrec/GenRec.Example.html) and the [generated Haskell code](https://wasabi315.github.io/genrec/haskell/src/GenRec.Example.html).
Run `make lib` to generate the Haskell code locally.

## Reference

- [Conor McBride, _Turing-Completeness Totally Free_](https://link.springer.com/chapter/10.1007/978-3-319-19797-5_13)
- [Pierre Dagand, _Bove-Capretta, Reloaded_](https://gallium.inria.fr/blog/bove-reloaded/)
