# Written on the Wall II — Conjecture 204 Disproof in Lean 4

Formalization of the disproof of **Written on the Wall II, Conjecture 204** (`WrittenOnTheWallII.GraphConjecture204.conjecture204`) from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture204.lean) in Lean 4 (`v4.36.0`).

## Statement

WOWII Conjecture 204 claimed that every finite connected simple graph $G$ on $n > 1$ vertices has a Hamiltonian path whenever

$$\mathrm{circ}_{\mathrm{ind}}(G) \ge 2 + \mathrm{median}(\overline{G}),$$

where $\mathrm{circ}_{\mathrm{ind}}(G)$ is the order of a largest induced cycle of $G$ and $\mathrm{median}(\overline{G})$ is the median of the degree sequence of the complement $\overline{G}$.

The theorem `WrittenOnTheWallII.GraphConjecture204.conjecture204` proves the negation of this claim.

## Counterexample & Proof Overview

Take the $8$-vertex bipartite graph on `Fin 8` with parts $L = \{0, 1, 2\}$ and $R = \{3, 4, 5, 6, 7\}$, where $3, 4$ are adjacent to all of $L$, and $5, 6, 7$ are adjacent to $\{0, 1\}$, $\{0, 2\}$, and $\{1, 2\}$ respectively:

- **Connectivity**: Every vertex reaches $0$ in at most $3$ steps.
- **Complement degree sequence & median**: $\overline{G}$ has sorted degree sequence $[3, 3, 3, 4, 4, 5, 5, 5]$, so $\mathrm{median}(\overline{G}) = (4 + 4)/2 = 4$ and $2 + \mathrm{median}(\overline{G}) = 6$.
- **Largest induced cycle**: The vertices $0 - 5 - 1 - 7 - 2 - 6 - 0$ form an induced $C_6$, giving $\mathrm{circ}_{\mathrm{ind}}(G) \ge 6$.
- **No Hamiltonian path**: Every walk alternates between $L$ and $R$, so any walk visits at most one more vertex in $R$ than in $L$. Since $|L| = 3$ and $|R| = 5$, no Hamiltonian path exists.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build` compiles `Solution` with 0 errors, 0 warnings, and 0 `sorry`
- **Axioms**: `propext`, `Classical.choice`, `Quot.sound` only
- **Statement fidelity**: `set_option pp.all true` output for `SimpleGraph.degreeSequence` and `WrittenOnTheWallII.GraphConjecture204.conjecture204` matches `Challenge.lean` identically

## References

- E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc*, Conjecture 204: https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html
- `google-deepmind/formal-conjectures`: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture204.lean

## Contributions and license

- Project lead: 洪浩淼 (Hong Haomiao)
- License: Apache-2.0

Hong Haomiao directed the project and maintains the repository. Gemini Neon generated and debugged the Lean proofs. Codex reviewed the metadata, recompiled the Lean files and checked the target signatures and axioms. The intentional placeholders in `Challenge.lean` specify the comparison targets.
