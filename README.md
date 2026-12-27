# zk-snark

A KZG-based SNARK written as Lean types, built up one lesson at a time.

## The five theorems

`Zk.Main` states them with bundled hypotheses: `Board` (what is published), `Trapdoor` (the toxic waste), `Board.Honest` (the ceremony was honest), and `chance` (the probability of an event under a uniform draw).

| Theorem | Says |
|---|---|
| `Board.complete` | an honest Peggy always convinces Victor |
| `Generic.sound` | an accepted algebraic proof yields a satisfying `witness`, or the sampled point was a root |
| `lucky` | `N` attempts of degree `d` land on a root with chance at most `N d / |F|` |
| `Board.hiding` | any event's chance moves by at most `2 (gates + 1) / |F|` between two secrets |
| `binding` | a breaker of binding wins no more often than a strong Diffie–Hellman solver |

| Module | Holds |
|---|---|
| `Zk.Main` | the five theorems, stated succinctly |
| `Zk.Board` | the published board, the trapdoor, and what an honest ceremony means |
| `Zk.Odds` | the chance of an event under a uniform draw |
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
| `Zk.Kzg` | KZG over an asymmetric pairing, and the proof that honest reveals pass |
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
| `Zk.Simulate.Oracle` | the points a sampled point must miss, and how many tables land on them |
| `Zk.Simulate.Count` | counting over tables and masks: two maps that agree off a bad set |
| `Zk.Simulate.Hidden` | Fiat–Shamir as a random table, and the per-table gap between real and simulated proofs |
| `Zk.Simulate.Statistical` | zero-knowledge over a random oracle, with no assumption on the hash |
| `Zk.Algebraic` | an algebraic Peggy's bundle, as coefficients on the published blocks |
| `Zk.Algebraic.Knowledge` | the extractor reads the secret off those coefficients |
| `Zk.Algebraic.Public` | with Victor's public share folded in, the extracted secret satisfies the whole circuit |
| `Zk.Generic` | an algebraic Peggy: every element she sends is any mix of the first group's published elements |
| `Zk.Generic.Weights` | elements at one weight, and the cancellation that rules out a quadratic term |
| `Zk.Generic.Extract` | each of Victor's checks, read at chosen weights |
| `Zk.Generic.Sound` | knowledge soundness: the extractor's secret satisfies the circuit, or the sampled point is a root |

## What is proved, and what is assumed

The pairing is asymmetric: commits, reveals and bundles live in `G`; the paired generator, the lifted hidden point and the weighted blocks live in `H`. Nothing maps `H` back to `G`, so Peggy cannot fold a weighted block into anything she sends.

- **Completeness** (`snark_complete'`). The whole concrete SNARK, bundle and public values included, accepts every honest Peggy. It assumes a trusted setup.
- **Knowledge soundness** (`generic_sound`). Peggy is algebraic: every element she sends is a mix of the first group's published elements: sealed powers, private wire blocks and mask blocks. Her commits may use the blocks too. If each of Victor's pairing checks holds as an identity in the weights and the hidden point, one of two things is true. Either the bundle's wire coefficients, with the public values added, satisfy the circuit, or the sampled point is a root of a nonzero defect. Binding comes free here. It needs no ideal `Binding` or `Linking` and no strong Diffie–Hellman. It needs only a field with an element other than `0` and `1`.
- **A lucky point** (`grinding`). With Fiat–Shamir as a random table, at most `N · d / |F|` of the tables let any of `N` attempts land on a root.
- **Zero-knowledge** (`zero_knowledge`). Draw the table and the masks uniformly. Then for any event, the chances under two satisfying secrets differ by at most `2 (gates + 1) / |F|`. The proof builds a simulator from the trapdoor and a bijection from masks to its view. It counts the tables where the sampled point hits the hidden point or a gate. It assumes only that the setup's hidden point is not a gate's point.
- **Degree cap.** `commitUpTo` reads only `cap + 1` sealed powers. `encode_degree` shows the honest polynomials fit under `gates + 2`, and `quotient_degree` shows each reveal's quotient fits under its polynomial's degree.
- **Binding as a game** (`reduce`, `advantage`). Outside the algebraic model, any break of binding solves strong Diffie–Hellman, over a uniform hidden point.

What no proof can close, because each is a hardness assumption or a model:

- **The algebraic group model.** It says that a checked identity holding at the secret weights and hidden point means it holds identically. This reduces to a discrete-log-style assumption.
- **Strong Diffie–Hellman,** for the game above.
- **The random oracle model** for the hash.
- **A trusted setup** whose toxic waste is destroyed.

`extract`, `knowledge` and `extract_satisfied` are earlier, weaker forms of `generic_sound` that assume ideal laws.

`lake build` needs `../mccfr` beside this folder, for its Mathlib and its `Style` linters.
