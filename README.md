# Kagey Problem 13: a density formula for OEIS A261865

For a positive integer $n$, [OEIS A261865](https://oeis.org/A261865) is the least positive integer
$k$ for which a positive integer multiple of $\sqrt{k}$ lies strictly between $n$ and $n + 1$.
This project proves [Peter Kagey's Problem 13](https://peterkagey.com/problems/013/): for every
squarefree $j \ge 2$, the set of positive indices where the sequence has value $j$ has natural density

$$\frac{1}{\sqrt{j}}\prod_{\substack{2\le s<j\\ s\text{ squarefree}}}\left(1-\frac{1}{\sqrt{s}}\right).$$

## Proof

1. For $s \ge 2$, a multiple of $\sqrt{s}$ lies in $(n, n+1)$ if and only if the fractional part of
   $n/\sqrt{s}$ exceeds $1 - 1/\sqrt{s}$ (`hits_iff_coordinateHit`).
2. The value at $n$ is $j$ if and only if $j$ succeeds and every squarefree $s$ with $2 \le s < j$
   fails (`isValue_iff_squarefree_competitors`).
3. The numbers $1$ and $1/\sqrt{s}$ are linearly independent over $\mathbb{Q}$
   (`noIntegerRelation_alpha`). Weyl's criterion gives equidistribution on the torus
   (`UnitAddTorus.tendsto_average_rotation`).
4. The conditions define a box with null boundary. Its Haar measure is the stated product
   (`UnitAddTorus.hasDensity_terminalBox`).

`KageyRegistry/Challenge.lean` states the result using only Mathlib.
`KageyRegistry/Solution.lean` proves the same declaration. The only `sorry` is in the Challenge.

## Provenance

This is a port to Lean 4.35 of the
[original Lean 4.27 proof](https://github.com/DomTheDeveloper/formal-conjectures/blob/796f5e8919a844d78e8bb683d1974e118aa263ee/FormalConjectures/OEIS/261865FinalAudit.lean).
The density definitions come from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) (Apache-2.0).
AI tools were used for the proof and the port. See `formalization.yaml`.

## Reproduction

```bash
lake exe cache get
lake build
lake comparator --config comparator.json
```
