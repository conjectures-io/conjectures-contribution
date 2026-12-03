# Sources

- Standalone Lean 4 formalization (`even_k_finiteness.lean`, 1,130 lines) proving unconditional finiteness (`Set.Finite`) and explicit computable upper bounds for ALL even block lengths `k = 2 * r >= 2` in Erdős Problem #686 (N = 25), via scaled integer polynomial square-root decomposition, simple-root nonvanishing of `R_r`, linear bound `u < 5 * v`, and explicit threshold `V0 r` (0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`).
- Public mirror (CI passing): https://github.com/acikgozibrahim032-hub/erdos686-lean4-proof/blob/main/proofs/even_k_finiteness.lean
