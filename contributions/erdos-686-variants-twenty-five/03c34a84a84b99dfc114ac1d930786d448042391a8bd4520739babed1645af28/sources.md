# Sources

Four standalone, zero-sorry Lean 4 structural formalizations (`[propext, Classical.choice, Quot.sound]`, Lean `v4.33.1` CI verified) for Erdős Problem #686 (`N = 25` and perfect-power generalizations):

- `square_n_even_k_finiteness.lean` (1,295 lines): Unconditional finiteness (`Set.Finite`) and explicit upper bounds for all perfect squares `N = c^2` (`c >= 2`) and all even `k = 2*r >= 2`, plus `erdos686_n0_excluded_all_k` (`n = 0` excluded for all `k >= 2`). Mirror: https://github.com/acikgozibrahim032-hub/erdos686-lean4-proof/blob/main/proofs/square_N_even_k_finiteness.lean
- `small_n_all_k.lean` (305 lines): Unconditional exclusion of all `0 <= n <= 200` for ALL `k >= 2` (even and odd; 5,226 pairs checked via reflective bracket checker). Mirror: https://github.com/acikgozibrahim032-hub/erdos686-lean4-proof/blob/main/proofs/small_n_all_k.lean
- `general_odd_k.lean` (861 lines): Universal odd-`k` midpoint reduction, `x < 2*y` (`k >= 5`), `O(1/y^2)` Diophantine approximation bound, universal `25 | (m + i)`, and `k = 5` unique `125 | (m + i)` & `0 < 25*y^5 - x^5 < 91*y^3`. Mirror: https://github.com/acikgozibrahim032-hub/erdos686-lean4-proof/blob/main/proofs/general_odd_k.lean
- `power_n_div_k_finiteness.lean` (1,152 lines): Unconditional finiteness (`Set.Finite`) and explicit computable upper bounds for all perfect powers `N = c^d` (`c >= 2`, `d >= 2`) and all `k = d*r` (`r >= 1`). Mirror: https://github.com/acikgozibrahim032-hub/erdos686-lean4-proof/blob/main/proofs/power_N_div_k_finiteness.lean
