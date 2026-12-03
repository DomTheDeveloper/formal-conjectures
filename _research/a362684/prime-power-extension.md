# Extending the seven-step orbit through two prime-power inputs

By Dom the Developer. The iteration is due to Kevin L. Schwartz and Christian N. K. Anderson. This research note concerns a restricted route to the active-iterate condition in [Unbounded.lean](Unbounded.lean).

- **Statement.** Write T for the A362684 step and z = 7,678,441. There are no nonnegative a,b, odd primes p,q and positive e such that T(2ᵃp²) = 2ᵇqᵉ and T(2ᵇqᵉ) = z. The known orbit from z is 7,678,441 → 6,092,672 → 47,089 → 18,554 → 9,271 → 8,669 → 8,667 → 0.
- For any positive output from 2ᵇqᵉ, the divisor-sum formula gives T(2ᵇqᵉ) − 2 = (q − 4·2ᵇ)(1 + q + ⋯ + qᵉ⁻¹). This follows by summing the divisors of 2ᵇ⁺¹qᵉ. At output z both factors are positive and odd, forcing e odd.
- For e ≥ 3 the geometric sum exceeds q² and divides z − 2. The checker exhausts all odd q up to the integer square root of z − 2 and, for each q, all geometric sums of length at least three and value at most z − 2. For each divisor it tests whether q minus the quotient is a power of two at least four. None qualify.
- For e = 1 write u = 2ᵃ and v = 2ᵇ. The second step gives q = z + 4v − 2. The first step gives vq − 2 = (p − 4u)(p + 1), hence (2p + 1 − 4u)² = (4u + 1)² + 4vq − 8. For each exponent pair modulo 60, one of the primes 5, 7, 13, 31, 61, 151, 331, 1321 either divides q or makes the right side a quadratic nonresidue. The checker calculates all square residues directly. Each of the eight primes divides 2⁶⁰ − 1, so all calculations apply to the complete residue class of both exponents. Also q exceeds every test prime.
- Run `python3 -I check_prime_power_extension.py` from this directory. This exhausts the proposed two-step route; unbounded lifetimes remain open.

Lean 4.33.1 independently evaluated the period-60 certificate in [PeriodCertificate.lean](PeriodCertificate.lean). The kernel checks that the eight square tables contain every square residue, that every modulus divides 2⁶⁰ − 1, and that the indicated obstruction holds for all 3,600 pairs. The exact integer checker also handles the higher-exponent case. The deduction from the divisor-sum formula is given above.
