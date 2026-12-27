# zk-snark

A KZG-based SNARK written as Lean types, built up one lesson at a time.

| Module | Holds |
|---|---|
| `Zk.Circuit` | the public matrices `L`, `R`, `O`, the public values, and what satisfies them |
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

## What is proved, and what is assumed

- **Completeness** holds outright for the concrete encoder with KZG (`snark_complete`). It assumes only that honest bundles pass (`Bundles`).
- **Soundness** (`extract`) assumes the ideal laws `Binding` and `Linking`. KZG never meets `Binding` literally (`not_binding`). What `reduce` shows instead is that any break of binding computes $(s - \tau)^{-1} \bullet g$. That is the strong Diffie–Hellman problem, assumed infeasible.
- **Zero-knowledge** is not proved. `hides` is the key fact: every revealed value is consistent with every secret. A full proof needs probability and a simulator.

Not modelled: KZG's degree cap, a concrete bundle, probability over the setup and the hash, and a statement that Peggy *knows* the secret.

`lake build` needs `../mccfr` beside this folder, for its Mathlib and its `Style` linters.
