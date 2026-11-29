/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import PowerfulNumbersDensity.Defs
import Mathlib

/-!
# Erdős–Szekeres (1935): Asymptotic density of powerful numbers

Proves `PowerfulNumbersDensity.asymptotic_erdos_szekeres`:
`Q(x) = (ζ(3/2) / ζ(3)) * x^(1/2) + O(x^(1/3))` as `x → ∞`.
-/

open Filter Asymptotics Real Finset
open scoped BigOperators

namespace PowerfulNumbersES

/- ### Part 1: Factorization of powerful numbers and positive integers -/

/-- Uniqueness of `a ^ 2 * b ^ k` for odd `k` and squarefree `b`. -/
lemma eq_of_sq_mul_pow_eq {k a₁ b₁ a₂ b₂ : ℕ} (hk : k % 2 = 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : Squarefree b₁) (hb₂ : Squarefree b₂)
    (h : a₁ ^ 2 * b₁ ^ k = a₂ ^ 2 * b₂ ^ k) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hb₁0 : b₁ ≠ 0 := hb₁.ne_zero
  have hb₂0 : b₂ ≠ 0 := hb₂.ne_zero
  have hfac : ∀ p, 2 * a₁.factorization p + k * b₁.factorization p =
      2 * a₂.factorization p + k * b₂.factorization p := by
    intro p
    have hp := congrArg (fun n => n.factorization p) h
    simp only [Nat.factorization_mul (pow_ne_zero 2 ha₁.ne') (pow_ne_zero k hb₁0),
      Nat.factorization_mul (pow_ne_zero 2 ha₂.ne') (pow_ne_zero k hb₂0),
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hp
    exact hp
  have hbeq : b₁ = b₂ := by
    apply Nat.eq_of_factorization_eq hb₁0 hb₂0
    intro p
    have h1 := hb₁.natFactorization_le_one p
    have h2 := hb₂.natFactorization_le_one p
    have h3 := hfac p
    interval_cases h1' : b₁.factorization p <;> interval_cases h2' : b₂.factorization p <;>
      simp_all <;> omega
  have haeq : a₁ = a₂ := by
    apply Nat.eq_of_factorization_eq ha₁.ne' ha₂.ne'
    intro p
    have h3 := hfac p
    rw [hbeq] at h3
    omega
  exact ⟨haeq, hbeq⟩

/-- Every product `a ^ 2 * b ^ 3` is powerful. -/
lemma powerful_sq_mul_cube (a b : ℕ) : (a ^ 2 * b ^ 3).Powerful := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  rcases hp with ⟨hprime, hdvd, _⟩
  rcases hprime.prime.dvd_mul.mp hdvd with ha | hb
  · have hpa : p ∣ a := hprime.prime.dvd_of_dvd_pow ha
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpa 2) (b ^ 3)
  · have hpb : p ∣ b := hprime.prime.dvd_of_dvd_pow hb
    have hp2 : p ^ 2 ∣ b ^ 3 := (pow_dvd_pow p (by decide : 2 ≤ 3)).trans (pow_dvd_pow_of_dvd hpb 3)
    exact dvd_mul_of_dvd_right hp2 (a ^ 2)

/-- For a positive powerful integer `n`, every prime factor has multiplicity at least `2`. -/
lemma two_le_factorization_of_powerful {n p : ℕ} (hn : n ≠ 0) (hpow : n.Powerful)
    (hp : p ∈ n.primeFactors) : 2 ≤ n.factorization p := by
  have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  exact (hprime.pow_dvd_iff_le_factorization hn).mp (hpow p hp)

/-- Factorization of a product of prime powers over a finset of primes. -/
lemma factorization_prod_prime_pow {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (e : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ s, p ^ e p).factorization q = if q ∈ s then e q else 0 := by
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hs p hp).ne_zero),
    Finsupp.finsetSum_apply]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hq : q ∈ s
  · simp only [hq, ↓reduceIte]
    rw [Finset.sum_eq_single_of_mem q hq]
    · rw [(hs q hq).factorization_self, mul_one]
    · intro p hp hpq
      rw [Nat.Prime.factorization (hs p hp), Finsupp.single_eq_of_ne hpq.symm, mul_zero]
  · simp only [hq, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpq : p ≠ q := fun h => hq (h ▸ hp)
    rw [Nat.Prime.factorization (hs p hp), Finsupp.single_eq_of_ne hpq.symm, mul_zero]

/-- Existence of the representation `n = a ^ 2 * b ^ 3` with `b` squarefree for positive powerful `n`. -/
lemma exists_sq_mul_cube_of_powerful {n : ℕ} (hn : 0 < n) (hpow : n.Powerful) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree b ∧ a ^ 2 * b ^ 3 = n := by
  let S := n.primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  let r : ℕ → ℕ := fun p => n.factorization p % 2
  let q : ℕ → ℕ := fun p => (n.factorization p - 3 * r p) / 2
  let a : ℕ := ∏ p ∈ S, p ^ q p
  let b : ℕ := ∏ p ∈ S, p ^ r p
  have ha : 0 < a := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
  have hb : 0 < b := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
  have hsqf : Squarefree b := by
    apply Nat.squarefree_of_factorization_le_one hb.ne'
    intro p
    rw [factorization_prod_prime_pow hS r p]
    dsimp only [r]
    split_ifs <;> omega
  have heq : a ^ 2 * b ^ 3 = n := by
    have h1 : a ^ 2 * b ^ 3 = ∏ p ∈ S, p ^ (2 * q p + 3 * r p) := by
      simp only [a, b, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm (q p) 2, mul_comm (r p) 3]
    rw [h1]
    have h2 : ∏ p ∈ S, p ^ (2 * q p + 3 * r p) = ∏ p ∈ S, p ^ n.factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hge := two_le_factorization_of_powerful hn.ne' hpow hp
      congr 1
      dsimp only [q, r]
      omega
    rw [h2]
    exact Nat.prod_factorization_pow_eq_self hn.ne'
  exact ⟨a, b, ha, hb, hsqf, heq⟩

/- ### Part 2: Exact counting formula for `Q x` -/

lemma counting_identity {x : ℝ} (hx : 0 ≤ x) :
    PowerfulNumbersDensity.Q x =
      ∑ b ∈ (Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 3)⌋₊).filter Squarefree,
        ⌊Real.sqrt (x / (b : ℝ) ^ 3)⌋₊ := by
  set M := ⌊x ^ ((1 : ℝ) / 3)⌋₊
  set B := (Finset.Icc 1 M).filter Squarefree
  set T : Finset (Σ _ : ℕ, ℕ) :=
    B.sigma fun b => Finset.Icc 1 ⌊Real.sqrt (x / (b : ℝ) ^ 3)⌋₊
  let φ : (Σ _ : ℕ, ℕ) → ℕ := fun p => p.2 ^ 2 * p.1 ^ 3
  have hset : ({n : ℕ | 0 < n ∧ n.Powerful ∧ (n : ℝ) ≤ x} : Set ℕ) = ↑(T.image φ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_sigma,
      Finset.mem_filter, Finset.mem_Icc, T, B, φ]
    constructor
    · rintro ⟨hn, hpow, hnx⟩
      obtain ⟨a, b, ha, hb, hsqf, rfl⟩ := exists_sq_mul_cube_of_powerful hn hpow
      refine ⟨⟨b, a⟩, ⟨⟨⟨hb, ?_⟩, hsqf⟩, ⟨ha, ?_⟩⟩, rfl⟩
      · -- b ≤ M
        rw [Nat.le_floor_iff (rpow_nonneg hx _)]
        have hb3 : (b : ℝ) ^ 3 ≤ x := by
          have ha1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
            nlinarith
          have hb3_nonneg : (0 : ℝ) ≤ (b : ℝ) ^ 3 := by positivity
          have hcast : (a : ℝ) ^ 2 * (b : ℝ) ^ 3 ≤ x := by exact_mod_cast hnx
          nlinarith
        have h1 : ((b : ℝ) ^ 3) ^ ((1 : ℝ) / 3) ≤ x ^ ((1 : ℝ) / 3) :=
          rpow_le_rpow (by positivity) hb3 (by positivity)
        have h2 : ((b : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = (b : ℝ) := by
          rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg b)]
          norm_num
        linarith
      · -- a ≤ ⌊√(x / b^3)⌋₊
        rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
        apply Real.le_sqrt_of_sq_le
        have hbpos : (0 : ℝ) < (b : ℝ) ^ 3 := by positivity
        rw [le_div_iff₀ hbpos]
        exact_mod_cast hnx
    · rintro ⟨⟨b, a⟩, ⟨⟨⟨hb, _⟩, _⟩, ⟨ha, ha_le⟩⟩, rfl⟩
      refine ⟨by positivity, powerful_sq_mul_cube a b, ?_⟩
      rw [Nat.le_floor_iff (Real.sqrt_nonneg _)] at ha_le
      have hsq : (a : ℝ) ^ 2 ≤ x / (b : ℝ) ^ 3 := by
        have hdiv : 0 ≤ x / (b : ℝ) ^ 3 := by positivity
        have := sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) a, Real.sqrt_nonneg (x / (b : ℝ) ^ 3)]) ha_le
        rwa [Real.sq_sqrt hdiv] at this
      have hbpos : (0 : ℝ) < (b : ℝ) ^ 3 := by positivity
      rw [le_div_iff₀ hbpos] at hsq
      exact_mod_cast hsq
  have hinj : Set.InjOn φ (T : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨b₁, a₁⟩ h₁ ⟨b₂, a₂⟩ h₂ hEq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, T, B] at h₁ h₂
    have ⟨ha, hb⟩ := eq_of_sq_mul_pow_eq (k := 3) (by decide) h₁.2.1 h₂.2.1 h₁.1.2 h₂.1.2 hEq
    subst ha hb
    rfl
  rw [PowerfulNumbersDensity.Q, hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj,
    Finset.card_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp

/- ### Part 3: Dirichlet series identity for `A` -/

/-- For real `s > 1`, `(riemannZeta s).re = ∑' n : ℕ, ((n : ℝ) ^ s)⁻¹`. -/
lemma re_riemannZeta_eq_tsum {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re = ∑' n : ℕ, ((n : ℝ) ^ s)⁻¹ := by
  have hs' : 1 < (s : ℂ).re := by simpa
  rw [zeta_eq_tsum_one_div_nat_cpow hs']
  have hsum : Summable fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (s : ℂ) :=
    Complex.summable_one_div_nat_cpow.mpr hs'
  have hre := Complex.reCLM.map_tsum hsum
  change Complex.reCLM (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (s : ℂ)) = _
  rw [hre]
  congr 1 with n
  change (1 / (n : ℂ) ^ (s : ℂ)).re = ((n : ℝ) ^ s)⁻¹
  rcases eq_or_ne n 0 with rfl | hn
  · have hs0 : s ≠ 0 := by linarith
    have hs0' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
    simp [Complex.zero_cpow hs0', Real.zero_rpow hs0]
  · have hcast : (n : ℂ) ^ (s : ℂ) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    rw [hcast, one_div, ← Complex.ofReal_inv, Complex.ofReal_re]

/-- The summand `1 / b^(3/2)` supported on squarefree `b`. -/
noncomputable def sqfTerm (b : ℕ) : ℝ :=
  if Squarefree b then ((b : ℝ) ^ ((3 : ℝ) / 2))⁻¹ else 0

lemma sqfTerm_nonneg (b : ℕ) : 0 ≤ sqfTerm b := by
  unfold sqfTerm
  split_ifs <;> positivity

lemma sqfTerm_le (b : ℕ) : sqfTerm b ≤ ((b : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
  unfold sqfTerm
  split_ifs
  · exact le_rfl
  · positivity

lemma summable_nat_rpow_three_halves : Summable fun n : ℕ => ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ :=
  Real.summable_nat_rpow_inv.mpr (by norm_num)

lemma summable_nat_rpow_three : Summable fun n : ℕ => ((n : ℝ) ^ (3 : ℝ))⁻¹ :=
  Real.summable_nat_rpow_inv.mpr (by norm_num)

lemma summable_sqfTerm : Summable sqfTerm :=
  Summable.of_nonneg_of_le sqfTerm_nonneg sqfTerm_le summable_nat_rpow_three_halves

/-- The constant `A = ζ(3/2)/ζ(3)` equals `∑' b, sqfTerm b`. -/
lemma A_eq_tsum_sqfTerm : PowerfulNumbersDensity.A = ∑' b : ℕ, sqfTerm b := by
  have h32 : (riemannZeta (3 / 2)).re = ∑' n : ℕ, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
    have h := re_riemannZeta_eq_tsum (s := (3 : ℝ) / 2) (by norm_num)
    push_cast at h
    exact h
  have h3 : (riemannZeta 3).re = ∑' n : ℕ, ((n : ℝ) ^ (3 : ℝ))⁻¹ := by
    have h := re_riemannZeta_eq_tsum (s := (3 : ℝ)) (by norm_num)
    push_cast at h
    exact h
  -- Bijection ℕ+ × {b : ℕ // Squarefree b} ≃ ℕ+ via (k, b) ↦ k^2 * b
  let Sqf := {b : ℕ // Squarefree b}
  let eFun : ℕ+ × Sqf → ℕ+ := fun p => ⟨p.1.1 ^ 2 * p.2.1, mul_pos (pow_pos p.1.2 2) (Nat.pos_of_ne_zero p.2.2.ne_zero)⟩
  have heBij : Function.Bijective eFun := by
    constructor
    · rintro ⟨⟨k₁, hk₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨k₂, hk₂⟩, ⟨b₂, hb₂⟩⟩ hEq
      have hval : k₁ ^ 2 * b₁ ^ 1 = k₂ ^ 2 * b₂ ^ 1 := by
        simpa [eFun] using congrArg Subtype.val hEq
      have ⟨hk, hb⟩ := eq_of_sq_mul_pow_eq (k := 1) (by decide) hk₁ hk₂ hb₁ hb₂ hval
      subst hk; subst hb; rfl
    · rintro ⟨n, hn⟩
      obtain ⟨b, k, hbpos, hkpos, hkb, hsqf⟩ := Nat.sq_mul_squarefree_of_pos hn
      exact ⟨(⟨k, hkpos⟩, ⟨b, hsqf⟩), Subtype.ext hkb⟩
  let e : ℕ+ × Sqf ≃ ℕ+ := Equiv.ofBijective eFun heBij
  let f : ℕ+ → ℝ := fun k => ((k.1 : ℝ) ^ (3 : ℝ))⁻¹
  let g : Sqf → ℝ := fun b => ((b.1 : ℝ) ^ ((3 : ℝ) / 2))⁻¹
  let h : ℕ+ → ℝ := fun n => ((n.1 : ℝ) ^ ((3 : ℝ) / 2))⁻¹
  have hf_sum : Summable f := summable_nat_rpow_three.comp_injective Subtype.val_injective
  have hg_sum : Summable g := summable_nat_rpow_three_halves.comp_injective Subtype.val_injective
  have hh_sum : Summable h := summable_nat_rpow_three_halves.comp_injective Subtype.val_injective
  have hcomp : ∀ p : ℕ+ × Sqf, f p.1 * g p.2 = h (e p) := by
    rintro ⟨⟨k, hk⟩, ⟨b, hb⟩⟩
    have heval : (e (⟨k, hk⟩, ⟨b, hb⟩)).1 = k ^ 2 * b := rfl
    dsimp only [f, g, h]
    rw [heval]
    push_cast
    rw [← mul_inv, mul_rpow (by positivity) (by positivity)]
    congr 1
    congr 1
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg k)]
    norm_num
  have hfg_sum : Summable fun p : ℕ+ × Sqf => f p.1 * g p.2 := by
    simp_rw [hcomp]
    exact hh_sum.comp_injective e.injective
  have hmul : (∑' k : ℕ+, f k) * (∑' b : Sqf, g b) = ∑' n : ℕ+, h n := by
    rw [hf_sum.tsum_mul_tsum hg_sum hfg_sum]
    simp_rw [hcomp]
    exact e.tsum_eq h
  let ePos : ℕ+ ≃ ℕ :=
    { toFun := fun k => k.1 - 1
      invFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
      left_inv := fun ⟨k, hk⟩ => Subtype.ext (Nat.sub_add_cancel hk)
      right_inv := fun n => Nat.add_sub_cancel n 1 }
  have hf_eq : ∑' k : ℕ+, f k = ∑' n : ℕ, ((n : ℝ) ^ (3 : ℝ))⁻¹ := by
    rw [summable_nat_rpow_three.tsum_eq_zero_add]
    have h0 : ((0 : ℕ) : ℝ) ^ (3 : ℝ) = 0 := by norm_num
    rw [h0, inv_zero, zero_add, ← ePos.tsum_eq (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹)]
    congr 1 with ⟨k, hk⟩
    change ((k : ℝ) ^ (3 : ℝ))⁻¹ = ((((k - 1) + 1 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹
    rw [Nat.sub_add_cancel hk]
  have hh_eq : ∑' n : ℕ+, h n = ∑' n : ℕ, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [summable_nat_rpow_three_halves.tsum_eq_zero_add]
    have h0 : ((0 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) = 0 := by
      rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
    rw [h0, inv_zero, zero_add,
      ← ePos.tsum_eq (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹)]
    congr 1 with ⟨k, hk⟩
    change ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ = ((((k - 1) + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹
    rw [Nat.sub_add_cancel hk]
  have hg_eq : ∑' b : Sqf, g b = ∑' b : ℕ, sqfTerm b := by
    change ∑' b : {b : ℕ | Squarefree b}, ((b.1 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ = _
    rw [tsum_subtype (s := {b : ℕ | Squarefree b}) (fun b : ℕ => ((b : ℝ) ^ ((3 : ℝ) / 2))⁻¹)]
    congr 1 with b
    simp [Set.indicator, sqfTerm]
  have hz3_pos : 0 < (riemannZeta 3).re := by
    rw [h3, ← hf_eq]
    have h1 : f ⟨1, by decide⟩ ≤ ∑' k : ℕ+, f k :=
      hf_sum.le_tsum ⟨1, by decide⟩ (fun k _ => by dsimp [f]; positivity)
    have hf1 : (0 : ℝ) < f ⟨1, by decide⟩ := by
      change (0 : ℝ) < (((1 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹
      norm_num
    linarith
  rw [PowerfulNumbersDensity.A, h32, h3, ← hf_eq, ← hh_eq, ← hg_eq, ← hmul,
    mul_div_cancel_left₀ _ (by rw [hf_eq, ← h3]; exact hz3_pos.ne')]

/- ### Part 4: Elementary telescoping tail bound and `O(x^(1/3))` error -/

lemma rpow_neg_three_halves_le_sub {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ ≤ 2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ) := by
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast (by omega : 0 < n - 1)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  set a := Real.sqrt ((n - 1 : ℕ) : ℝ)
  set b := Real.sqrt (n : ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr hn1
  have hb : 0 < b := Real.sqrt_pos.mpr hn0
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have ha2 : a ^ 2 = (n : ℝ) - 1 := by rw [Real.sq_sqrt hn1.le, hcast]
  have hb2 : b ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
  have hrpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * b := by
    have : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [this, rpow_add hn0, rpow_one, ← Real.sqrt_eq_rpow]
  rw [hrpow, div_sub_div _ _ ha.ne' hb.ne', le_div_iff₀ (mul_pos ha hb)]
  -- Need: ((n : ℝ) * b)⁻¹ * (a * b) ≤ 2 * b - 2 * a
  -- Multiply by (n : ℝ) * b > 0, equivalently a * b ≤ 2 * (b - a) * n * b,
  -- using b^2 - a^2 = 1 so (b - a) * (b + a) = 1.
  have hdiff : (b - a) * (b + a) = 1 := by nlinarith
  have hprod : 0 < (n : ℝ) * b := mul_pos hn0 hb
  rw [inv_mul_eq_div, div_le_iff₀ hprod]
  -- Goal: a * b ≤ (2 * b - 2 * a) * (n * b)
  -- Since (b - a) * (b + a) = 1, (2 * b - 2 * a) * (b + a) = 2.
  -- Multiply both sides by (b + a) > 0:
  have hba : 0 < b + a := add_pos hb ha
  have hkey : a * b * (b + a) ≤ 2 * ((n : ℝ) * b) := by
    have : a * (b + a) ≤ 2 * (n : ℝ) := by nlinarith
    nlinarith
  nlinarith

lemma tail_bound {M : ℕ} (hM : 1 ≤ M) :
    ∑' k : ℕ, sqfTerm (k + (M + 1)) ≤ 2 / Real.sqrt (M : ℝ) := by
  have hsum : Summable fun k : ℕ => sqfTerm (k + (M + 1)) :=
    (summable_nat_add_iff (M + 1)).mpr summable_sqfTerm
  apply le_of_tendsto hsum.hasSum.tendsto_sum_nat
  refine Filter.Eventually.of_forall fun N => ?_
  let u : ℕ → ℝ := fun m => 2 / Real.sqrt (m : ℝ)
  have hle : ∑ k ∈ Finset.range N, sqfTerm (k + (M + 1)) ≤
      ∑ k ∈ Finset.range N, (u (k + M) - u (k + M + 1)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hk2 : 2 ≤ k + (M + 1) := by omega
    have hstep := rpow_neg_three_halves_le_sub hk2
    have hsub : k + (M + 1) - 1 = k + M := by omega
    have hadd : k + (M + 1) = k + M + 1 := by omega
    rw [hsub, hadd] at hstep
    exact (sqfTerm_le _).trans (by dsimp only [u]; simpa [hadd] using hstep)
  have htele : ∑ k ∈ Finset.range N, (u (k + M) - u (k + M + 1)) = u M - u (N + M) := by
    have := Finset.sum_range_sub' (fun k => u (k + M)) N
    simpa [add_assoc, add_comm, add_left_comm] using this
  have hu_nonneg : 0 ≤ u (N + M) := by dsimp [u]; positivity
  linarith

lemma error_bound {x : ℝ} (hx : 1 ≤ x) :
    |(PowerfulNumbersDensity.Q x : ℝ) - PowerfulNumbersDensity.A * x ^ ((1 : ℝ) / 2)| ≤
      4 * x ^ ((1 : ℝ) / 3) := by
  have hx0 : 0 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  set M := ⌊x ^ ((1 : ℝ) / 3)⌋₊
  have hx13_ge1 : 1 ≤ x ^ ((1 : ℝ) / 3) := Real.one_le_rpow hx (by positivity)
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using hx13_ge1)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_le : (M : ℝ) ≤ x ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hlt_M1 : x ^ ((1 : ℝ) / 3) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  -- Split A = partial sum up to M + tail
  have hA_split : PowerfulNumbersDensity.A =
      (∑ b ∈ (Finset.Icc 1 M).filter Squarefree, ((b : ℝ) ^ ((3 : ℝ) / 2))⁻¹) +
        ∑' k : ℕ, sqfTerm (k + (M + 1)) := by
    rw [A_eq_tsum_sqfTerm, ← summable_sqfTerm.sum_add_tsum_nat_add (M + 1)]
    congr 1
    have h0 : sqfTerm 0 = 0 := by
      simp [sqfTerm, not_squarefree_zero]
    rw [Finset.sum_range_succ', h0, add_zero]
    have hIcc : (Finset.range M).map ⟨Nat.succ, Nat.succ_injective⟩ = Finset.Icc 1 M := by
      ext n
      simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk, Finset.mem_Icc]
      constructor
      · rintro ⟨k, hk, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨n - 1, by omega, by omega⟩
    rw [← hIcc, Finset.sum_filter, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    rfl
  set B := (Finset.Icc 1 M).filter Squarefree
  set S_main : ℝ := ∑ b ∈ B, ((b : ℝ) ^ ((3 : ℝ) / 2))⁻¹
  set tail : ℝ := ∑' k : ℕ, sqfTerm (k + (M + 1))
  -- Main term difference bound: |Q(x) - S_main * x^(1/2)| ≤ x^(1/3)
  have hmain : |(PowerfulNumbersDensity.Q x : ℝ) - S_main * x ^ ((1 : ℝ) / 2)| ≤
      x ^ ((1 : ℝ) / 3) := by
    rw [counting_identity hx0, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc |∑ b ∈ B, ((⌊Real.sqrt (x / (b : ℝ) ^ 3)⌋₊ : ℝ) -
            ((b : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * x ^ ((1 : ℝ) / 2))|
        ≤ ∑ b ∈ B, |(⌊Real.sqrt (x / (b : ℝ) ^ 3)⌋₊ : ℝ) -
            ((b : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * x ^ ((1 : ℝ) / 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ B, (1 : ℝ) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
          have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
          have hterm : ((b : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * x ^ ((1 : ℝ) / 2) =
              Real.sqrt (x / (b : ℝ) ^ 3) := by
            rw [Real.sqrt_eq_rpow, div_rpow hx0 (by positivity),
              ← rpow_natCast (b : ℝ) 3, ← rpow_mul hbpos.le]
            norm_num
            ring
          rw [hterm]
          set t := Real.sqrt (x / (b : ℝ) ^ 3)
          have ht0 : 0 ≤ t := Real.sqrt_nonneg _
          have hfl1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
          have hfl2 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
          rw [abs_le]
          constructor <;> linarith
      _ = (B.card : ℝ) := by simp
      _ ≤ ((Finset.Icc 1 M).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ = (M : ℝ) := by simp
      _ ≤ x ^ ((1 : ℝ) / 3) := hM_le
  -- Tail bound: |tail * x^(1/2)| ≤ 3 * x^(1/3)
  have htail_nonneg : 0 ≤ tail := tsum_nonneg fun k => sqfTerm_nonneg _
  have htail : |tail * x ^ ((1 : ℝ) / 2)| ≤ 3 * x ^ ((1 : ℝ) / 3) := by
    rw [abs_of_nonneg (mul_nonneg htail_nonneg (by positivity))]
    have ht1 : tail ≤ 2 / Real.sqrt (M : ℝ) := tail_bound hM1
    have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
    have h2 : tail * x ^ ((1 : ℝ) / 2) ≤ (2 / Real.sqrt (M : ℝ)) * x ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right ht1 (by positivity)
    have h3 : (2 / Real.sqrt (M : ℝ)) * x ^ ((1 : ℝ) / 2) ≤ 3 * x ^ ((1 : ℝ) / 3) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hsqrtM_pos]
      have hsplit : x ^ ((1 : ℝ) / 2) = x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 6) := by
        rw [← rpow_add hxpos]
        norm_num
      rw [hsplit]
      have hkey : 2 * x ^ ((1 : ℝ) / 6) ≤ 3 * Real.sqrt (M : ℝ) := by
        have hsq : (2 * x ^ ((1 : ℝ) / 6)) ^ 2 ≤ (3 * Real.sqrt (M : ℝ)) ^ 2 := by
          have hx6 : (x ^ ((1 : ℝ) / 6)) ^ 2 = x ^ ((1 : ℝ) / 3) := by
            rw [← rpow_natCast, ← rpow_mul hx0]
            norm_num
          have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
          rw [mul_pow, hx6, mul_pow, Real.sq_sqrt hMpos.le]
          linarith
        nlinarith [Real.rpow_nonneg hx0 ((1 : ℝ) / 6), hsqrtM_pos]
      have hx13_nonneg : 0 ≤ x ^ ((1 : ℝ) / 3) := by positivity
      nlinarith
    linarith
  -- Combine via triangle inequality
  have hcomb : (PowerfulNumbersDensity.Q x : ℝ) - PowerfulNumbersDensity.A * x ^ ((1 : ℝ) / 2) =
      ((PowerfulNumbersDensity.Q x : ℝ) - S_main * x ^ ((1 : ℝ) / 2)) - tail * x ^ ((1 : ℝ) / 2) := by
    rw [hA_split]
    ring
  rw [hcomb]
  have := abs_sub ((PowerfulNumbersDensity.Q x : ℝ) - S_main * x ^ ((1 : ℝ) / 2))
    (tail * x ^ ((1 : ℝ) / 2))
  linarith

end PowerfulNumbersES

open Filter Asymptotics Real in
public theorem PowerfulNumbersES.asymptotic_erdos_szekeres_proof :
    (fun x : ℝ => (PowerfulNumbersDensity.Q x : ℝ) -
      PowerfulNumbersDensity.A * x ^ ((1 : ℝ) / 2)) =O[atTop]
      fun x => x ^ ((1 : ℝ) / 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact PowerfulNumbersES.error_bound hx
