# Kagey's density conjecture for multiples of square roots (OEIS A261865)

For a positive integer $n$, [OEIS A261865](https://oeis.org/A261865) is the least positive integer
$k$ for which a positive integer multiple of $\sqrt{k}$ lies strictly between $n$ and $n + 1$.
The smallest radicands take most of the indices: $1/\sqrt{2} \approx 70.7\%$ of the values are $2$.
Peter Kagey asked for the density of every value in
[Problem 13](https://peterkagey.com/problems/013/) of his Open Problem Collection and
[conjectured the answer](https://peterkagey.com/blog/2021/05/my-favorite-sequences-a261865/).
This project proves the conjecture.

**Product form** (`density_formula`). For every squarefree $j \ge 2$, the set of positive indices
where the sequence has value $j$ has natural density

$$\frac{1}{\sqrt{j}}\prod_{\substack{2\le s<j\\ s\text{ squarefree}}}\left(1-\frac{1}{\sqrt{s}}\right).$$

**Recursive form** (`density_recursion`). Every value $j$ has a natural density $d_j$. If $j \ge 2$ is
squarefree, then $d_j = \frac{1}{\sqrt{j}}\left(1 - \sum_{i<j} d_i\right)$. Otherwise $d_j = 0$.

The bound $j \ge 2$ is necessary. The value $1$ never occurs, but the product formula gives $1$ for
$j = 1$. The other questions on the problem page are not addressed.

The product reflects the asymptotic independence of the events "a multiple of $\sqrt{s}$ lies in
$(n, n+1)$" for distinct squarefree $s \ge 2$. The result belongs to the study of uniform distribution modulo one
and of Beatty-type sequences.

## Proof

1. For $s \ge 2$, a multiple of $\sqrt{s}$ lies in $(n, n+1)$ if and only if the fractional part of
   $n/\sqrt{s}$ exceeds $1 - 1/\sqrt{s}$ (`hits_iff_coordinateHit`).
2. The value at $n$ is $j$ if and only if $j$ succeeds and every squarefree $s$ with $2 \le s < j$
   fails (`isValue_iff_squarefree_competitors`).
3. The numbers $1$ and $1/\sqrt{s}$, for finitely many squarefree $s \ge 2$, are linearly independent
   over $\mathbb{Q}$ (`noIntegerRelation_alpha`). The proof shows that the discriminant of the square
   roots under the trace form is not zero (`Real.linearIndependent_sqrt_squarefree`). Weyl's
   criterion gives equidistribution on the torus (`UnitAddTorus.tendsto_average_rotation`).
4. The conditions define a box with null boundary. Its Haar measure is the stated product
   (`UnitAddTorus.hasDensity_terminalBox`).
5. Every value is squarefree and at least $2$ (`IsValue.two_le_and_squarefree`), so every other $j$ has
   density $0$. The sum of the product formula over smaller values telescopes
   (`sum_predictedDensity`). This gives the recursion.

`KageyRegistry/Challenge.lean` states the result using only Mathlib.
`KageyRegistry/Solution.lean` proves the same declarations. The only uses of `sorry` are in the
Challenge.

## Sources and provenance

- The conjecture is due to Peter Kagey. His pages give no proof.
- Weyl's equidistribution criterion (1916) and the linear independence of roots of integers
  (Besicovitch, 1940) are classical. The project proves the cases that it needs from Mathlib.
- A search of the OEIS entry, Kagey's pages, the Palomar registry and the web in December 2026 found no
  earlier proof. This search was not exhaustive, and no priority is claimed.
- The product formula was first formalized in an
  [earlier Lean 4.27 edition](https://github.com/DomTheDeveloper/formal-conjectures/blob/796f5e8919a844d78e8bb683d1974e118aa263ee/FormalConjectures/OEIS/261865FinalAudit.lean)
  by the same author. This edition ports that proof to Lean 4.35 and adds the recursive form.
- The density definitions come from
  [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) (Apache-2.0).
- AI agents produced the argument, the Lean proof and the port under the author's supervision. No
  human review of this edition is claimed. See `formalization.yaml`.

The license is Apache-2.0.

## Reproduction

```bash
lake exe cache get
lake build
lake comparator --config comparator.json
```
