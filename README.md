# The uniform density hypothesis for zeros of the Riemann zeta function

Let N(σ,T) be the sum of the analytic multiplicities of the zeros ρ of ζ with σ ≤ Re ρ ≤ 1 and 0 < Im ρ ≤ T. For every ε > 0 there is a single C > 0 such that

$$N(\sigma,T)\le C\,T^{2(1-\sigma)+\varepsilon}\qquad(1/2\le\sigma\le1,\ T\ge2).$$

The Lean declaration has no hypotheses beyond the displayed numerical restrictions. It imports the community formalization of Levent Alpöge’s Riemann hypothesis theorem. The density estimate is a classical consequence of RH. Steven Enamakel previously formalized the same estimate using an upper bound of order T log T.

At σ = 1/2, put p = 1 + ε and let m(ρ) be the order of vanishing of the entire completion 2ξ at ρ. Its order-one growth gives a finite sum Sₚ = ∑ m(ρ)‖ρ‖⁻ᵖ over its nonzero zeros. Inside the counting rectangle ζ and 2ξ have the same zero multiplicities and each zero has 0 < ‖ρ‖ ≤ 2T. The contribution m(ρ) is bounded by (2T)ᵖ m(ρ)‖ρ‖⁻ᵖ. Summing over the rectangle gives N(1/2,T) ≤ (2T)ᵖ Sₚ. For σ > 1/2, RH makes the count zero. Thus C = 1 + 2ᵖ Sₚ works on the entire closed interval. The value of the constant is existential in the theorem.

`DensityRegistry/Challenge.lean` states the result using Mathlib and exposes both counting definitions. `DensityRegistry/Solution.lean` proves the identical declaration. Each is built independently. The only admitted declaration is the statement template in the Challenge.

## Provenance

- [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/DensityHypothesis.lean) and [multiplicity convention](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjecturesForMathlib/NumberTheory/RiemannZetaZeros.lean).
- [Earlier independent Lean proof by Steven Enamakel](https://github.com/senamakel/density-rh/blob/91ffb87856da458ef93fcc139af0d1d389a82af2/Unconditional/DensityUnconditional.lean).
- [Original weighted proof by @domthedeveloper](https://github.com/DomTheDeveloper/math/tree/15ab5ef9aa579c89d879dc59ab2a8c2a8979b9e9/proofs/zeta-density-weighted). It uses [Salvatore Mercuri’s summability theorem](https://github.com/smmercuri/zeta/blob/4704234df2d97563936adcaf0b89e2f8955389f9/Zeta/Hadamard/ZeroSummability.lean). This edition retains the weighted argument and obtains summability from [Tau Ceti’s finite-order theorem](https://github.com/TauCetiProject/TauCeti/blob/2a9233e5be32675476ae438bef6f6dd4ba93eb64/TauCeti/Analysis/Complex/GrowthOrder/Zero/Summability.lean).
- [Community RH proof](https://github.com/leanprover-community/riemann-hypothesis/blob/cebbd89278ddbc159aa0b878fbd4061705b62c22/src/Main.lean). The proof and its contributors are credited in that project.

## Reproduction

Use the Lean release in `lean-toolchain` and the revisions in `lake-manifest.json`. Run `lake exe mathlib/cache get` and `lake build +DensityRegistry.Challenge +DensityRegistry.Solution`. The pinned Palomar workflow runs the independent comparison from `comparator.json`.
