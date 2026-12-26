# Lean coverage

dIHlHIb

**Main theorem: NOT proved.** The upper bound abs(P − R)/abs(P) < (10 − √u)u³ for arbitrary inputs is not proved in Lean. `Upper.strict` proves it only from the hypotheses in `Upper.Budget`, and no theorem shows that every execution of Algorithm 11 satisfies them. Proved unconditionally: the Section 7 family for p ≥ 16, its rate, and the necessity of 10 (`Mixed.sharp_lower`).

Use Lean 4.19.0 with Std. Run `sh check.sh` for the proofs, dependency audit and three negative tests. No uses of `native_decide`. The original MIT code and CC BY 4.0 text terms apply.

## The family and the sharp lower bound

- **PROVED** — `Mixed.precision` and `Mixed.every_precision` give the family for every p ≥ 16. `Mixed.front` proves input validity and the product, cross sum and fused rounding cells in Section 7. `Mixed.back` proves the reverse cells, the first nonzero remainder and the exact second and final compressions. `Mixed.error_identity` gives the signed error from these cells. `Mixed.rate` proves that the gap between 10 and this family's normalized error lies strictly between t/q and 151t/q.
- **PROVED** — `Mixed.sharp_lower` excludes every rational coefficient below 10 as a uniform bound, using even precisions. This proves necessity. Sufficiency of 10 for arbitrary inputs is **NOT covered**.

Take q = 2^p, k = t/2. The shaping equations use q = 4k² or 2k². `Row` stores offsets so the two tie patterns can share the same proof. A coordinate at level j has unit u^j. The five inputs use levels 1, 2, 1, 2, 3. `Cell q m x d h e` records a rounding on spacing m with exact input x/d, rounded coordinate h and residual e/d. All its winners are interior to their specified binades. The comparison tests both midpoints and parity. The mesh at the first emission is 64k in u³ units. These meshes are powers of two at the precisions in `Mixed.precision`. The two final sums use small signed integers with magnitude below q and hence are exact. The returned words are H+2 at level 1 and r₁, r₂ at level 3. Both `exactP` and `returned` have unit u⁵. Dividing `gap` by `exactP` gives the deficit in the normalized coefficient.

## Arbitrary inputs

- **PROVED** — `Losses.compress_exact`, `Losses.reverse_exact` and `Losses.five_losses` prove conservation through every emission branch and the Section 2 identity for exact transforms. `Losses.example_exact` supplies an exact transform. `Losses.grid_zero` gives the final common-grid divisibility implication.
- **PROVED in part** — `Midpoints.smaller` and `Midpoints.larger_residue` prove the two mesh arguments of Section 6. `Midpoints.larger_parity` forces even K in the second case. `Midpoints.like_sign` and `Midpoints.opposite` give the final signed bounds. `Midpoints.examples` checks concrete residues. Here M is q times the paper's M₁, E is qη, d is an integer radius for the scaled fused distance. The required size, approximation and sign hypotheses are explicit.
- **NOT covered** — deriving the transform specification from elementary operations, arbitrary-input error sizes, propagation of common grids, output nonoverlap, deriving all the local rounding conditions from Algorithm 11, the unconditional upper bound and hence the full supremum theorem. The finite C grid search and the historical identification at p = 53 are outside the proof.

## Strict upper bound under explicit estimates

- **PROVED** — In this section t denotes ⌈√q⌉. `Upper.format` constructs it at every p ≥ 6. `Upper.strict` proves qE < (10q−t)P from `Upper.Budget`. This implies the paper's strict coefficient bound under those hypotheses, since t/q ≥ √u. The proof handles both product ranges, bounds the denominator and forces a small leading-word offset and a small deficit in the hard case.
- **PROVED** — `Upper.exclude` rules out that combination of offsets and deficit under the local rounding conditions. It derives the two midpoint constraints, forces the parity of K, and eliminates both sign patterns. `Upper.local_example`, `Upper.example_budget` and `Upper.example_strict` check nonvacuity on the p = 16 family, including the case with four large losses.
- **PROVED in part** — the universal strict inequality. The proof starts with the product, loss, compression, grid and rounding constraints described below. Showing that every execution has those properties is **NOT covered**.

For a positive common scale W, P represents W times the positive product. E represents Wq³ times absolute error. The variables l, c, d, z, T in `Budget` are the five loss magnitudes in the same units as E. `Large` and `Small` give the respective rounding and truncation bounds on the two sides of XY = 3/2. `Small.localData` requires additional constraints when T vanishes and the four individual losses exceed 1, 1, 1, 2 in u³ units.

In `Local`, I and J are the leading offsets in u units. The lower input magnitudes are (q−K)u², Mu² and Nu³. A and B are product magnitudes in u² units. The signed remainders a and b in u³ units take the respective product directions as positive. D uses the direction of the third input word n. The signs σ and τ compare the first and second low words with n. In the direction of lm, g is the cross-sum remainder in u² units and e the signed difference between the exact fused input and C in u⁴ units. The hypotheses specify local mesh membership, size caps, exactness of a short difference and the two large rounding binades.
