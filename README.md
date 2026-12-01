# Erdős–Szekeres (1935) Asymptotic Formula for Powerful Numbers in Lean 4

A standalone, sorry-free Lean 4 / Mathlib (`v4.35.0-rc2`) formalization proving the Erdős–Szekeres (1935) asymptotic formula (`PowerfulNumbersDensity.asymptotic_erdos_szekeres`), matching [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean) verbatim:

$$Q(x) = \frac{\zeta(3/2)}{\zeta(3)}\, x^{1/2} + O(x^{1/3}).$$

## Proof Outline

1. **Unique square-cube factorization:** Every positive powerful integer $n$ factors uniquely as $n = a^2 b^3$ with $a \ge 1$ and $b \ge 1$ squarefree, giving $Q(x) = \sum_{b \le x^{1/3},\, b\text{ sqfree}} \lfloor \sqrt{x / b^3} \rfloor$.
2. **Dirichlet series constant:** Using the bijection $\mathbb{N}_+ \times \{b : \text{squarefree}\} \simeq \mathbb{N}_+$ via $(k, b) \mapsto k^2 b$ and `Summable.tsum_mul_tsum`, $\zeta(3) \sum_{b\text{ sqfree}} b^{-3/2} = \zeta(3/2)$.
3. **Explicit error bound:** Combining the floor rounding error $\le x^{1/3}$ with the elementary telescoping tail bound $\sum_{b > M} b^{-3/2} \le 2 / \sqrt{M}$ yields $|Q(x) - (\zeta(3/2)/\zeta(3)) x^{1/2}| \le 4 x^{1/3}$ for all $x \ge 1$.

## Verification

```bash
lake build
lake env leanchecker Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0. See [LICENSE](LICENSE).

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`AI-assisted Lean 4 formalization (gemini-4-neon)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
