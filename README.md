# A sharp error bound for the double-word by triple-word product

**dIHlHIb**

**Lean status.** [`Binary.main`](lean/Main.lean) proves the strict bound below for every p ≥ 6, admissible signed binary words and nonzero P in the expanded exact-transform model. The upper bound allows either nearest neighbor at ties. The matching examples at every p ≥ 16 require the even choice on the rounding cells described below. See [Lean verification](#lean-verification).

## Question and answer

How large can the relative error of Algorithm 11 in *Algorithms for Triple-Word
Arithmetic* be, in units of the cube of the unit roundoff? Write `P` for the
exact product of the input sums, `R` for the sum of the returned words and
`u = 2^(-p)`. At every binary precision `p >= 6` and for every nonzero product,

```text
abs(P - R) / abs(P) < (10 - sqrt(u)) u^3.
```

**10 is the least constant uniform in precision.** If `E_p` is the supremum
of the relative error divided by `u^3`, the paper proves
`sqrt(u) <= 10 - E_p < 151 sqrt(2) sqrt(u)` for `p >= 16`.
It does not identify the exact worst case at fixed precision.

The [paper](paper.pdf) gives the proof. Its [LaTeX source](paper.tex)
contains the same text and formulas. The PDF was built from paper.tex with pdfTeX.

## Prior work

[The 2019 article](https://doi.org/10.1109/TC.2019.2918451) by Nicolas
Fabiano, Jean-Michel Muller and Joris Picot, Theorem 8,
states the bound `(10.5 + 39u) u^3`. Its equation (3) supplies a binary64
example with normalized error about 9.99999814. That example is the starting
point for the two-parity construction in Section 7. Its appearance at p = 53
is prior work. The new assertions concern the uniform optimum, the strict
finite-precision estimate and the two-sided rate.

The article omits the proof of Theorem 8. A public
[Rocq development](https://github.com/thery/DoubleCover/tree/main/code/tttriple/threewords)
states that it proves this same bound (file `ThreeProdDW.v`). No statement on
sharpness was seen there.

The [2026 renormalization note](https://arxiv.org/abs/2611.35409) by
Yuanyuan Yang concerns related summation blocks. Work by Tomonori Kouya on
[branch-free multiplication](https://arxiv.org/abs/2603.14926)
and [multiword fused operations](https://arxiv.org/abs/2607.11391)
studies different operation sequences. No earlier proof of these three
statements was found in the accessible literature searched. The search
was incomplete. The full text of the ARITH 2026 paper by Jeannerod, Joldeş,
Louvet and Muller on
[extended-precision FMA under parameterized double-word overlap](https://doi.org/10.1109/ARITH69512.2026.00012)
could not be retrieved. Its abstract concerns `ab + c` with double-word
operands and does not mention triple words.

## One-command check

From this directory, with Python 3.9 or newer and assertions enabled, run

```sh
python3 -B programs/check.py
```

The standard-library checker uses signed integers on a shared power-of-two
grid. It rounds the elementary additions and subtractions of the error-free
transforms, checks their residuals, verifies admissibility and output spacing,
replays the paper's family and tests both random and directed inputs. It
compares the positive margin with the square root by squaring integers.
Printed decimals are truncated for display. The four counts correspond to
the nonzero-remainder tests in order 00, 01, 10, 11. Success ends with
`All checks passed.`

Neither program writes any files.

For more cases use `python3 -B programs/check.py --full --show`.
The option `--pause` inserts short pauses between batches. The signed
random generator varies exponent gaps and includes zero tails. The directed
generator varies both parities, signs, binade crossings and midpoint offsets.

### Optional finite enumeration

With a POSIX C compiler supporting 128-bit integers and a leading-zero
intrinsic, run

```sh
cc -O2 programs/grid.c -o grid && ./grid
```

An optional positive argument to `grid` inserts that many microseconds of
sleep between slices. The C search at p = 6 uses exact transform residuals.
It covers all normalized positive heads, every sign and significand on
the following tail grid, all valid double-word endpoints, and zero padding.

| Component | Nonzero magnitude |
| --- | --- |
| Double-word low | u/2 through u, filtered by nearest-even |
| Triple-word middle | u through the predecessor of 2u |
| Triple-word low | u² through the predecessor of 2u² |

There are 276,956,160 cases. The maximum on this grid is exactly
`8956936192 / 1154857608`, about 7.75587928. The maximizing integer tuple
is `(4352, 49, 270336, -7808, -120)`, with units `2^-12` for the first
two coordinates and `2^-18` for the last three. The Python check replays
this case separately.

## Lean verification

The pointwise proof now derives the paper's size, compression, grid and
rounding estimates from the inputs. Lean uses integer coordinates in a
binary unit for each operand, with no bound on the exponent gaps. The head
of the double word must be a nearest word to its sum. The triple obeys the
strict spacing and zero rules in [Limits](#limits). The operation sequence
uses one nearest-rounding function, the two fused operations and
`S(a,b) = (h, a+b−h)` with `h = F(a+b)`. Both sum and product residuals are
representable. The elementary implementation of S remains outside Lean.

For each p ≥ 16, `Binary.everyPrecision` gives an admissible execution
with the matching rate for every nearest function satisfying `EvenCells`.
This condition prescribes the even midpoint choice on the positive cells
specified in [Cells.lean](lean/Cells.lean).
`Binary.least` gives a violation for each rational coefficient below 10.
Lean gives the pointwise and witness inequalities for the rate. That ordinary round-to-nearest-even satisfies `EvenCells`, and the passage to a real supremum, are paper arguments.

Run `sh check.sh` with Python 3 and Lean 4.19.0 (core and Std). Use `lean`
on PATH or set `LEAN` to the executable. See [STATUS.md](STATUS.md) for
the precise hypotheses, axiom reports and three negative tests.

## Limits

The arithmetic assumes unbounded binary exponents, round to nearest with
even ties, exact sum and product transforms and the two indicated fused
operations. A double word requires that rounding its sum recover the head.
Each next triple word has magnitude strictly below one ulp of its predecessor.
A zero predecessor requires zero successors. Zero products are exact and
have no relative-error ratio. An unfused evaluation, the shorter Algorithm 12,
subnormal range effects, overflow and alternative input conventions are
outside the proof. No finite grid covers arbitrary exponent gaps. The
programs test the mathematics without furnishing a formal verification.
Lean excludes P = 0 from the bound and does not verify the separate
zero-product claim or output nonoverlap.

## Authorship and license

This work was written with heavy use of AI systems. Two independent AI
reviews re-derived the original paper proof. The first also rewrote the text
and the programs. Both reviews predate the new Lean work.
An independent AI reader compared the added Lean statements with the text. No human expert or journal has reviewed this work. The programs are under the MIT
License and the text is under CC BY 4.0. See [LICENSE](LICENSE) and
[CITATION.cff](CITATION.cff).
