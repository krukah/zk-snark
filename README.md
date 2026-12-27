# zk-snark

A KZG-based SNARK written as Lean types, built up one lesson at a time.

| Module | Holds |
|---|---|
| `Zk.Circuit` | the public matrices `L`, `R`, `O`, the public values, and what satisfies them |
| `Zk.Circuit.Public` | a secret split into its public values and its private part |
| `Zk.Label` | the names of the four polynomials |
| `Zk.Four` | one item for each label, as an applicative functor |
| `Zk.Proof` | the message Peggy sends Victor |
| `Zk.Toolkit` | Peggy's tools: encode, commit, sample, reveal, bundle |
| `Zk.Prove` | Peggy's whole job |
| `Zk.Accepts` | Victor's decision |
| `Zk.Laws` | what completeness and soundness need from the tools |
| `Zk.Complete` | an honest Peggy always convinces Victor |
| `Zk.Linking` | bundles tie `A`, `B`, `C` to one secret |
| `Zk.Defect` | how far four polynomials are from the identity |
| `Zk.Sound` | if Victor accepts, the identity holds or the sampled point is a root of the defect |
| `Zk.Encode` | the concrete encoder: Lagrange columns plus random multiples of the vanishing polynomial |
| `Zk.Encode.Identity` | the concrete encoder obeys `Encodes` |
| `Zk.Encode.Hide` | a mask can move any revealed value to any target |
| `Zk.Kzg` | KZG, and the proof that honest reveals pass |
| `Zk.Forge` | a leaked hidden point opens any commit to any value |
| `Zk.Reduce` | two reveals of different values give the sealed inverse of `hidden - point` |
| `Zk.Snark` | the concrete tools, and their completeness |
| `Zk.Extract` | if Victor accepts, a satisfying secret exists or the sampled point is a root of the defect |
| `Zk.Chance` | counting: a nonzero polynomial has few roots, and grinding over many attempts rarely helps |
| `Zk.Game` | the strong Diffie–Hellman game, and a solver built from any break of binding |
| `Zk.Game.Advantage` | the solver wins on at least as many hidden points as the breaker |
| `Zk.Encode.Degree` | every encoded polynomial has degree at most `gates + 2` with linear masks |
| `Zk.Capped` | a commit that reads only the first `cap + 1` sealed powers, equal to the full one under the cap |
| `Zk.Bundle` | the concrete bundle: published blocks, Peggy's private mix, Victor's public share, and his pairing check |
| `Zk.Bundle.Complete` | the honest bundle's value in the exponent |
| `Zk.Bundle.Snark` | honest bundles pass, and the whole concrete SNARK is complete with no assumed laws |
| `Zk.Shear` | affine bijections of the field, and shears of pairs |
| `Zk.Simulate` | linear masks, and the simulator that never sees the secret |
| `Zk.Simulate.View` | the bijection from masks to the simulator's random values |
| `Zk.Simulate.Values` | the view is the masked values at the hidden and the sampled point |
| `Zk.Simulate.Reveal` | an honest reveal's value, and the quotient's value off the gates |
| `Zk.Simulate.Match` | the encoded values are the view, completed with the quotient |
| `Zk.Simulate.Zero` | the real proof is the simulator's output on the view |
| `Zk.Simulate.Hidden` | zero-knowledge: proofs of any two secrets are distributed alike |
| `Zk.Algebraic` | an algebraic Peggy's bundle, as coefficients on the published blocks |
| `Zk.Algebraic.Knowledge` | the extractor reads the secret off those coefficients |
| `Zk.Algebraic.Public` | with Victor's public share folded in, the extracted secret satisfies the whole circuit |

## What is proved, and what is assumed

- **Completeness** holds for the whole concrete SNARK, bundle included (`snark_complete'`). It assumes a trusted setup and published blocks built from the same hidden point and weights.
- **Soundness** (`extract`) assumes the ideal laws `Binding` and `Linking`. KZG never meets `Binding` literally (`not_binding`).
- **Binding as a game.** `reduce` turns any break of binding into $(s - \tau)^{-1} \bullet g$. `advantage` counts it: over a uniform hidden point, the solver of strong Diffie–Hellman wins at least as often as the breaker. That the solver rarely wins is the assumption.
- **Probability of a lucky point.** `grinding` bounds the tables of Fiat–Shamir answers where any of `N` attempts lands on a root: at most `N * d / |F|` of them. The hash is modelled as a uniformly random table.
- **Degree cap.** `commitUpTo` reads only `cap + 1` sealed powers, `encode_degree` shows the honest polynomials fit under `gates + 2`, and `quotient_degree` shows each reveal's quotient fits under its polynomial's degree.
- **Zero-knowledge** (`zero_knowledge`). With linear masks drawn uniformly, a proof lands in any set of proofs equally often for any two satisfying secrets. The proof builds a simulator from the trapdoor and a bijection from masks to its random values. It assumes that the hidden point is not a gate point and that the sampled point avoids the hidden point and every gate (`Avoids`). A real hash meets `Avoids` only with high probability.
- **Knowledge** (`knowledge`, `extract_knowledge`). If Peggy is algebraic, she builds her bundle from the published blocks, and the coefficients she uses are the secret. This needs the tether to hold as an identity in the hidden point and the weights (`Symbolic`). That step is the algebraic group model's assumption, not a proof. Two limits:
  - The model gives Peggy no use of the weighted blocks in her bundle. With a symmetric pairing she could add a constant to `A` that way. Pinocchio closes this by publishing the weighted blocks only in the second group.
- **Public values.** Peggy's bundle mixes only the private wires. Victor adds the public wires' share himself (`Blocks.opened`), so the extracted secret agrees with the public values (`extract_satisfied`). This assumes Peggy puts nothing on the public wires' blocks (`Private`), as in Pinocchio, where those blocks are in Victor's key only.

`lake build` needs `../mccfr` beside this folder, for its Mathlib and its `Style` linters.
