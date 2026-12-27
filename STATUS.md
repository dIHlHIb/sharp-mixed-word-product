# Lean coverage

dIHlHIb

**The strict pointwise bound is proved for the expanded Algorithm 11.** Let q = 2^p, u = 1/q, P = (X+l)(Y+m+n) and R = `Binary.product F X l Y m n`. For nonzero P write e = q³ abs(P−R)/abs(P). Lean now derives the hypotheses of the earlier conditional upper bound from the admissible inputs and nearest rounding.

| Claim | Theorem | Status |
|---|---|---|
| For every p ≥ 6, every `Nearest q F` and all `Admissible` inputs with P ≠ 0, e < 10−√u. | [`Binary.main`](lean/Main.lean) in terms of `Binary.Sharp` | PROVED |
| For word operands, the exact sum residual is a word and the fused product residual rounds to itself under nearest rounding at these precisions. | [`Binary.sumResidual`, `productResidual`](lean/Transforms.lean) | PROVED |
| Conservation through compression and the five-loss identity for an exact sum transform. | `Losses.compress_exact`, `reverse_exact`, `five_losses` | PROVED |
| Under `Upper.Format` and `Upper.Budget`, qE < (10q−t)P in the scaled notation below. | `Upper.strict`, `Upper.exclude` | PROVED |
| Normalized word inputs on a `Base` scale, with `Upper.Format` and `Nearest`, imply the strict scaled estimate. | `Binary.localData`, `execution`, [`normalized`](lean/Normalized.lean) | PROVED |
| Section 7 family for both parities, p ≥ 16, with admissibility, signed error, compression and rate. | `Mixed.precision`, `every_precision`, `rate`, [`Binary.witness`](lean/Witness.lean) | PROVED |
| At each p ≥ 16 a nearest function satisfying `EvenCells` exists. Every such function has admissible inputs with 0 < R < P and s/q < 10−e < 151s/q for some positive integer s with q ≤ s² ≤ 2q. | `Binary.cells`, [`Binary.everyPrecision`](lean/Sharpness.lean) | PROVED |
| For integers A, B with B > 0 and A < 10B, some p ≥ 16, nearest F satisfying `EvenCells` and admissible inputs with P > 0 give e > A/B. | `Mixed.sharp_lower` for the cells, `Binary.least` for the execution | PROVED |
| Real supremum E_p and √u ≤ 10−E_p < 151√2 √u for p ≥ 16, least uniform real coefficient 10. Lean supplies the universal inequality, witnesses and rational exclusions. The supremum, the passage to real coefficients and the fact that round-to-nearest-even satisfies `EvenCells` remain on paper. | `Binary.main`, `everyPrecision`, `least` | PARTLY PROVED |
| Exactness for zero products, the elementary operations implementing S, output nonoverlap, Python tests, finite C grid search and historical identification at p = 53. | — | NOT covered |

## Inputs, rounding and the pointwise statement

In [Binary.lean](lean/Binary.lean) a `Word q z` has integer coordinate z = a·2^j with j natural and abs(a) < q. This includes zero. Use a common binary unit within each operand and their product as the output unit. The integer model allows arbitrary signs and exponent gaps. `Nearest q F` requires one function on integers taking each input to a nearest word. Either tied neighbor is allowed.

[`Admissible`](lean/Words.lean) requires `Round q (X+l) X`, so X is a nearest word to X+l. At a tie this does not require F(X+l) = X. The other four coordinates are words. For (x,y) = (Y,m) and (m,n), `Next` requires x = y = 0 or a power of two d with d ≤ abs(x) < 2d and q abs(y) < 2d. Zero tails are allowed. `Binary.main` requires P ≠ 0. Its conclusion `Sharp` is exactly

`Δ = 10q abs(P) − q⁴ abs(P−R),    Δ > 0,    Δ² > q abs(P)².`

Both signs of P are covered. `normalize` rescales the operands separately by signed powers of two. `extend` gives a compatible nearest function on the rescaled grid, and `product_scale` transports the execution. `exampleMain` uses (−64,0) and (4096,−64,1) at p = 6.

The [product](lean/Execution.lean) uses rounded heads and exact differences for the transforms, fuses lm+d and Xn+b before rounding, rounds D+a and performs the reverse sum and compression. For two words and nearest F, `sumResidual` proves `Word q (x+y−F(x+y))` under `Precision q` (even q ≥ 64). `productResidual` also assumes `Power q` and proves `F(xy−F(xy)) = xy−F(xy)`. The paper's expansion of S is used directly. Its implementation by rounded additions and subtractions is a separate question.

## The family and the sharp lower bound

Take q = 2^p and t = 2k. Here t² = q for even p and t² = 2q for odd p. The shaping equations use q = 4k² or 2k², respectively. `Row` stores offsets so the two tie patterns can share the same proof. A coordinate at level j has unit u^j. The five inputs use levels 1, 2, 1, 2, 3. `Cell q m x d h e` records a rounding on spacing m with exact input x/d, rounded coordinate h and residual e/d. All its winners are interior to their specified binades. The comparison tests both midpoints and parity. The mesh at the first emission is 64k in u³ units. These meshes are powers of two at the precisions in `Mixed.precision`. The two final sums use small signed integers with magnitude below q and hence are exact. The returned words are H+2 at level 1 and r₁, r₂ at level 3. Both `exactP` and `returned` have unit u⁵. Dividing `gap` by `exactP` gives the deficit in the normalized coefficient.

For `Mixed.Shape`, `Mixed.front` proves input validity and the product, cross-sum and fused rounding cells. `Mixed.back` checks the reverse cells, the first nonzero remainder and the exact second and final compressions. Given these cells, `Mixed.error_identity` gives `exactP − returned = 10q² − 160kq − 26q + 52k`. `Mixed.rate` puts the deficit strictly between t/q and 151t/q. `Mixed.sharp_lower` uses even precisions in its proof.

The bridge to the algorithm is [`EvenCells`](lean/Cells.lean). For every `Pick q x y m` the function must return y at x. Here m is a power of two, y is a word divisible by m, qm < 2y and 2 abs(x−y) ≤ m. Equality requires y divisible by 2m. These are positive cells with the even midpoint rule. The predicate imposes no further choices outside them. `Pick.separate` and `Pick.unique` justify the choices. With `Precision q`, `Power q`, `Nearest`, `EvenCells` and `Mixed.Shape`, `Binary.witness` identifies the output with `returned` via `runFront` and `runBack`. `exampleRate` specializes the existence result to p = 16.

## Arbitrary inputs and the strict estimate

- `Losses.example_exact` supplies an exact transform. `Losses.grid_zero` says a multiple of a positive mesh of magnitude strictly below one mesh spacing is zero. With `Precision q` and nearest rounding, `Binary.Round.grid` preserves divisibility by a power of two d, and `Round.error` gives 2 abs(x−F(x)) ≤ d for abs(x) ≤ qd. `existsNearest` gives existence.
- `Binary.fromTail` and `propagate` establish the common grid under their cross-product, divisibility and size hypotheses. `truncation` uses `Scale`, nearest rounding, `Cross`, the leading grid, a cap on j and four reverse tail bounds. `truncExample` gives a zero-tail example. `forward`, `reverse`, `balance` and `truncCosts` supply the size, loss and compression bounds used by `Binary.strict`.
- `Binary.caps`, `products` and `denominator` derive the product hypotheses for normalized inputs. `offsets`, `place`, `twoWords`, `difference`, `fusion`, `addition` and `localData` discharge the remaining `LocalCase` condition in `execution`. `exampleExecution` uses unit operands. `normalizedExample` tests p = 6.

### Strict upper bound under explicit estimates

Here t = ⌈√q⌉. `Upper.format` supplies `Format` at every p ≥ 6. Since t/q ≥ √u, `Upper.strict` implies the strict coefficient bound under its budget hypotheses. It handles both product ranges, bounds the denominator and forces small leading offsets and a small deficit in the hard case. `Upper.exclude` rules out that combination under `Local` using the two midpoint constraints, parity and both sign patterns. `Upper.local_example`, `example_budget` and `example_strict` check the p = 16 family, including the case with four large losses.

For a positive common scale W, P represents W times the positive product. E represents Wq³ times absolute error. The variables l, c, d, z, T in `Budget` are the five loss magnitudes in the same units as E. `Large` and `Small` give the respective rounding and truncation bounds on the two sides of XY = 3/2. `Small.localData` requires additional constraints when T vanishes and the four individual losses exceed 1, 1, 1, 2 in u³ units.

In `Local`, I and J are the leading offsets in u units. The lower input magnitudes are (q−K)u², Mu² and Nu³. A and B are product magnitudes in u² units. The signed remainders a and b in u³ units take the respective product directions as positive. D uses the direction of the third input word n. The signs σ and τ compare the first and second low words with n. In the direction of lm, g is the cross-sum remainder in u² units and e the signed difference between the exact fused input and C in u⁴ units. The hypotheses specify local mesh membership, size caps, exactness of a short difference and the two large rounding binades.

In Section 6, `Midpoints.smaller` and `larger_residue` give the mesh arguments under their explicit size, approximation and sign hypotheses. `larger_parity` forces even K in the second case. `like_sign` bounds D+a and `opposite` gives a short even difference A−B. `examples` and `instances` check concrete residues. In these lemmas M is q times the paper's M₁, E is qη and d is an integer radius for the scaled fused distance.

## Rebuilding and trust

Run `sh check.sh` with Python 3 and Lean 4.19.0 (core and Std). Use `lean` on PATH or set `LEAN` to the executable. The script checks the version and builds every module in a fresh temporary directory with the package's [toolchain pin](lean-toolchain), including under elan. It rejects proof holes and added axioms, compares the complete reports byte for byte with [AXIOMS.txt](lean/AXIOMS.txt) and removes the directory. The only permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. No proof uses native evaluation. Three negative tests require Lean to reject changes to the coefficient in `sharp_lower`, the signed error in `every_precision` and the bound in `Upper.strict`.

The original MIT code and CC BY 4.0 text terms apply. This work was written with heavy use of AI systems. No human expert or journal has reviewed this work.
