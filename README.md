# trotsky-lean-bristol

Leon Trotsky likeness (2 of Wands · Dominion), Drew Arrowood's house.

This package proves that the prosecution's inference from a 1932 meeting between Holtzman and Sedov at the Hotel Bristol to Holtzman being an agent is a valid syllogism, that those premises plus the hypothesis that the Bristol did not exist in 1932 are inconsistent, and that a term equals itself while a quantity that depends on time need not take the same value at two times.

The certificate checks the steps of those proofs; it does not check the definitions, the premises, or the historical data, and it does not show that the trial testimony was false — that comes from the Dewey Commission's evidence, which enters here only as a hypothesis.

## Background

Paraphrase only. At the first Moscow trial in August 1936, the defendant E. S. Holtzman testified that in 1932 he met Leon Sedov at the Hotel Bristol in Copenhagen and was taken to Trotsky. The prosecution argued that such a meeting made him an agent of a Trotskyist terrorist center. The Dewey Commission, whose findings were published as *Not Guilty* in 1938, found that the Hotel Bristol in Copenhagen had been demolished in 1917, and that Sedov was not in Copenhagen then.

## Sources

- The first Moscow trial (August 1936).
- *The Case of Leon Trotsky* (1937).
- *Not Guilty* (1938).
- Trotsky, "The ABC of Materialist Dialectics" (December 1939).

Proofs are in `Trotsky/Copenhagen.lean` and `Trotsky/Identity.lean`. The toolchain is pinned in `lean-toolchain`. `lake build` checks the proofs. `AXIOMS.md` is the output of `#print axioms` on each main theorem.
