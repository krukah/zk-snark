# zk-snark

A KZG-based SNARK written as Lean types, built up one lesson at a time.

## The six theorems

| Theorem | Module | Says |
|---|---|---|
| `Board.complete` | `Zk.Board.Complete` | an honest Peggy always convinces Victor |
| `Generic.sound` | `Zk.Generic.Sound` | an accepted algebraic proof yields a satisfying `witness`, or the sampled point was a root |
| `Forger.rare` | `Zk.Generic.Forger` | under Fiat–Shamir, an algebraic Peggy with `N` hash queries forges with chance at most `N (2 cap + gates) / |F|` |
| `Board.simulates` | `Zk.Board.Hiding` | a simulator that never sees the secret matches any event's chance within `(gates + 1) / |F|` |
| `Board.hiding` | `Zk.Board.Hiding` | between two secrets, any event's chance differs by at most `2 (gates + 1) / |F|` |
| `Groups.binding` | `Zk.Groups.Binding` | a breaker of binding wins no more often than a strong Diffie–Hellman solver |

`src/Check.lean` pins these, `Board.capped` and `Setup.Trusted.forge` to Lean's three standard axioms.

These types keep the statements short:

| Type | Holds |
|---|---|
| `Board` | what is published: the setup, the circuit's blocks, the gate points |
| `Trapdoor` | the toxic waste: the hidden point and the three weights |
| `Board.Honest` | the ceremony was honest: everything published hides one trapdoor, and the gate points are apart |
| `Forger` | an algebraic Peggy's proof for each of `N` hash queries, each commit of degree at most `cap` |
| `Grind` | `N` attempts at a root, each nonzero of degree at most `d` |
| `Groups` | the generators and the pairing, before a hidden point is chosen |
| `Three`, `Four` | one item per port of a gate (`a`, `b`, `c`), and the same with the quotient `h` |
| `chance` | the probability of an event under a uniform draw (a `Draw` is a hash table plus masks) |

## Modules

Each row keeps one idea to itself.

| Layer | Modules | Keeps to itself |
|---|---|---|
| Probability | `Chance`, `Chance.Near`, `Oracle`, `Grind` | that a chance is a count of outcomes |
| Circuit | `Port`, `Label`, `Circuit`, `Circuit.Public` | how wires feed gates |
| Protocol | `Proof`, `Toolkit`, `Verifier`, `Toolkit.Lawful`, `Defect`, `Carries` | which commitment scheme is underneath |
| Encoding | `Masked`, `Encode` | interpolation, and division by the vanishing polynomial |
| KZG | `Setup`, `Setup.Trusted`, `Setup.Reveal`, `Setup.Capped`, `Setup.Forge` | Victor's pairing check of a reveal, and division by `X - point` |
| The concrete SNARK | `Trapdoor`, `Blocks`, `Blocks.Trusted`, `Board`, `Board.Honest`, `Board.Complete`, `Board.Capped` | how the bundle ties the commits to one secret |
| Zero-knowledge | `Simulate`, `Simulate.Clear`, `Simulate.View`, `Simulate.Exact`, `Board.Hiding` | the bijection from masks to what they open |
| Knowledge soundness | `Algebraic`, `Generic`, `Generic.Accepted`, `Generic.Sound`, `Generic.Forger` | how the extractor isolates each weight |
| Binding | `Groups`, `Groups.Faithful`, `Breach`, `Groups.Binding` | the reduction to strong Diffie–Hellman |

## What is proved, and what is assumed

The pairing is asymmetric. Commits, reveals and bundles live in `G`. The paired generator, the lifted hidden point and the weighted blocks live in `H`. Nothing maps `H` back to `G`, so Peggy cannot fold a weighted block into anything she sends.

- **Completeness** (`Board.complete`). The whole concrete SNARK, bundle and public values included, accepts every honest Peggy, given an honest ceremony.
- **Knowledge soundness** (`Generic.sound`). Peggy is algebraic: every element she sends mixes the first group's published elements, which are the sealed powers, the private wire blocks and the mask blocks. If each of Victor's pairing checks holds as an identity in the weights and the hidden point, there are two outcomes. Either the bundle's wire coefficients, plus the public values, satisfy the circuit, or the sampled point is a root of the proof's nonzero `flaw`. It needs only a field with an element other than `0` and `1`.
- **Soundness under Fiat–Shamir** (`Forger.rare`). Each of `N` hash queries carries an algebraic proof chosen from the other answers. The chance over a uniform table that some query is accepted while its witness fails is at most `N (2 cap + gates) / |F|`, where `cap` bounds the committed polynomials' degree. It joins `Generic.sound` with `Grind.rare`: a forged query's answer is a root of its nonzero flaw.
- **Zero-knowledge** (`Board.simulates`, `Board.hiding`). Draw the hash table and the linear masks uniformly. The simulator builds a proof from the trapdoor and random values, never the secret. For a satisfying secret, any event's chance is within `(gates + 1) / |F|` of its chance under the simulator: the two proofs are equal unless the sampled point hits the hidden point or a gate. So the chances under two satisfying secrets differ, in absolute value, by at most `2 (gates + 1) / |F|`.
- **Degree cap** (`Board.capped`). With linear masks, every honest commit and reveal reads only the first `gates + 3` sealed powers.
- **Binding as a game** (`Groups.binding`). Outside the algebraic model, any break of binding solves strong Diffie–Hellman, over a uniform hidden point. `Setup.Trusted.forge` shows why the hidden point must stay secret: it opens any commit to any value.

What no proof can close, because each is a hardness assumption or a model:

- **The algebraic group model.** It says that a check holding at the secret weights and hidden point holds identically. This rests on a discrete-log-style assumption.
- **Strong Diffie–Hellman,** for the game above.
- **The random oracle model** for the hash.
- **A trusted setup** whose toxic waste is destroyed.

`lake build` needs `../mccfr` beside this folder, for its fetched Mathlib. The `Style` linters come from `github:krukah/lint`; `lake build --wfail` turns each finding into a failure, as CI does.
