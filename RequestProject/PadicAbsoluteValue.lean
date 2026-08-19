import Mathlib
import RequestProject.Chevalley

/-!
# Section 2: The p-adic Valuation and Absolute Value

This file formalises the statements of Section 2 of the paper
*An Exposition of Monsky's Theorem* (W. Sablan):

* Definition 2.1 -- the `p`-adic valuation `v_p : ℚ → ℤ ∪ {∞}`;
* Definition 2.2 -- absolute values on a field, and the non-archimedean condition;
* Proposition 2.3 -- `|x| > |y|` implies `|x + y| = |x|` for a non-archimedean absolute value;
* Definition 2.4 -- the `p`-adic absolute value `|x|_p = p ^ (-v_p x)`;
* Example 2.5 -- `|1|₂ = 1` and `|2|₂ = 1/2`;
* Remark 2.6 -- for an integer `n`, `|n|₂ < 1` if and only if `n` is even;
* the theorem of Chevalley quoted at the end of the section: the `p`-adic absolute
  value extends to a non-archimedean absolute value on `ℝ`.

All statements are proved.  Chevalley's extension theorem, which the paper quotes from the
literature, is proved in `RequestProject.Chevalley` and imported here.
-/

namespace Monsky

open scoped BigOperators

/-!
## Definition 2.1 (the `p`-adic valuation)

For a nonzero rational `x = p ^ n * (a / b)` with `a, b` coprime to `p`, the `p`-adic
valuation of `x` is `n`.  In the paper the value at `0` is `∞`; in this formalisation we
use Mathlib's `padicValRat`, which is `ℤ`-valued and uses the junk value `0` at `x = 0`.
The value at `0` is never used: it is always mediated through the `p`-adic absolute
value (Definition 2.4), which is defined to be `0` at `0`.
-/

/-- **Definition 2.1.** The `p`-adic valuation of a rational number. -/
noncomputable def padicValuation (p : ℕ) (x : ℚ) : ℤ := padicValRat p x

/-- The `p`-adic valuation of an integer power of `p` is the exponent. -/
theorem padicValRat_zpow_self (p : ℕ) [hp : Fact p.Prime] (n : ℤ) :
    padicValRat p ((p : ℚ) ^ n) = n := by
  have hp0 : ((p : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨k, hk | hk⟩ := n.eq_nat_or_neg
  · subst hk
    rw [zpow_natCast, padicValRat.pow hp0, padicValRat.self hp.out.one_lt]
    simp
  · subst hk
    rw [zpow_neg, padicValRat.inv, zpow_natCast, padicValRat.pow hp0,
      padicValRat.self hp.out.one_lt]
    simp

/-- The defining property of the `p`-adic valuation (Definition 2.1): if
`x = p ^ n * (a / b)` with `a` and `b` integers coprime to `p`, then `v_p x = n`. -/
theorem padicValuation_eq_of_repr (p : ℕ) [hp : Fact p.Prime] (n : ℤ) (a b : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) (hb0 : b ≠ 0) :
    padicValuation p ((p : ℚ) ^ n * (a / b)) = n := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
  have hpn : ((p : ℚ)) ^ n ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hab : ((a : ℚ) / (b : ℚ)) ≠ 0 :=
    div_ne_zero (by exact_mod_cast ha0) (by exact_mod_cast hb0)
  rw [padicValuation, padicValRat.mul hpn hab, padicValRat_zpow_self,
    padicValRat.div (by exact_mod_cast ha0) (by exact_mod_cast hb0),
    padicValRat.of_int, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd ha,
    padicValInt.eq_zero_of_not_dvd hb]
  simp

/-!
## Definition 2.2 (absolute values)

An absolute value on a field `K` is a map `|.| : K → ℝ` which is strictly positive away
from `0`, vanishes exactly at `0`, is multiplicative and satisfies the triangle
inequality.  This is exactly Mathlib's bundled `AbsoluteValue K ℝ`, which we record
under the name `FieldAbsoluteValue`.  The non-archimedean condition (4') is Mathlib's
`IsNonarchimedean`.
-/

/-- **Definition 2.2.** An absolute value on a field `K`. -/
abbrev FieldAbsoluteValue (K : Type*) [Field K] := AbsoluteValue K ℝ

/-- The four axioms of Definition 2.2 hold for a `FieldAbsoluteValue`. -/
theorem fieldAbsoluteValue_axioms {K : Type*} [Field K] (v : FieldAbsoluteValue K) :
    (∀ x : K, x ≠ 0 → 0 < v x) ∧ (∀ x : K, v x = 0 ↔ x = 0) ∧
      (∀ x y : K, v (x * y) = v x * v y) ∧ (∀ x y : K, v (x + y) ≤ v x + v y) :=
  ⟨fun _ hx => v.pos hx, fun _ => v.eq_zero, v.map_mul, v.add_le⟩

/-- **Definition 2.2 (4').** An absolute value is non-archimedean when
`|x + y| ≤ max {|x|, |y|}` for all `x, y`.  This is Mathlib's `IsNonarchimedean`. -/
theorem isNonarchimedean_iff {K : Type*} [Field K] (v : FieldAbsoluteValue K) :
    IsNonarchimedean v ↔ ∀ x y : K, v (x + y) ≤ max (v x) (v y) := Iff.rfl

/-- **Proposition 2.3.** For a non-archimedean absolute value, if `|x| > |y|` then
`|x + y| = |x|`. -/
theorem absoluteValue_add_eq_of_lt {K : Type*} [Field K] (v : FieldAbsoluteValue K)
    (hv : IsNonarchimedean v) {x y : K} (h : v y < v x) :
    v (x + y) = v x := by
  have h1 : v (x + y) ≤ max (v x) (v y) := hv x y
  have h2 : v x ≤ max (v (x + y)) (v y) := by
    have := hv (x + y) (-y)
    simpa using this
  rw [max_eq_left h.le] at h1
  rcases le_max_iff.1 h2 with h3 | h3 <;> linarith

/-!
## Definition 2.4 (the `p`-adic absolute value)
-/

/-- **Definition 2.4.** The `p`-adic absolute value `|x|_p = p ^ (-v_p x)` on `ℚ`
(with `|0|_p = 0`, corresponding to `v_p 0 = ∞`). -/
noncomputable def padicAbs (p : ℕ) (x : ℚ) : ℝ := (padicNorm p x : ℝ)

/-- The `p`-adic absolute value is given by `p ^ (-v_p x)` away from `0`
(Definition 2.4). -/
theorem padicAbs_eq_zpow (p : ℕ) [Fact p.Prime] {x : ℚ} (hx : x ≠ 0) :
    padicAbs p x = (p : ℝ) ^ (-(padicValuation p x)) := by
  rw [padicAbs, padicValuation, padicNorm.eq_zpow_of_nonzero hx]
  push_cast
  ring

/-- The `p`-adic absolute value is an absolute value on `ℚ` (Definition 2.4). -/
theorem padicAbs_isAbsoluteValue (p : ℕ) [Fact p.Prime] :
    ∃ v : FieldAbsoluteValue ℚ, ⇑v = padicAbs p := by
  refine ⟨⟨⟨padicAbs p, ?_⟩, ?_, ?_, ?_⟩, rfl⟩
  · intro x y; simp [padicAbs, padicNorm.mul]
  · intro x; simpa [padicAbs] using (padicNorm.nonneg (p := p) x)
  · intro x
    simpa [padicAbs] using IsAbsoluteValue.abv_eq_zero (padicNorm p) (x := x)
  · intro x y
    have h := padicNorm.triangle_ineq (p := p) x y
    simpa [padicAbs] using (by exact_mod_cast h :
      ((padicNorm p (x + y) : ℚ) : ℝ) ≤ (padicNorm p x : ℝ) + (padicNorm p y : ℝ))

/-- The `p`-adic absolute value is non-archimedean (Definition 2.4). -/
theorem padicAbs_isNonarchimedean (p : ℕ) [Fact p.Prime] :
    IsNonarchimedean (padicAbs p) := by
  intro x y
  have h := padicNorm.nonarchimedean (p := p) (q := x) (r := y)
  have : ((padicNorm p (x + y) : ℚ) : ℝ) ≤ ((max (padicNorm p x) (padicNorm p y) : ℚ) : ℝ) :=
    by exact_mod_cast h
  simpa [padicAbs] using this

/-- **Example 2.5.** `|1|₂ = 1`. -/
theorem padicAbs_two_one : padicAbs 2 1 = 1 := by
  rw [padicAbs, padicNorm.one]; norm_num

/-- **Example 2.5.** `|2|₂ = 1/2`. -/
theorem padicAbs_two_two : padicAbs 2 2 = 1 / 2 := by
  have h : padicNorm 2 (2 : ℚ) = 1 / 2 := by
    rw [show ((2 : ℚ)) = ((2 : ℕ) : ℚ) by norm_num, padicNorm.padicNorm_p (by norm_num)]
    norm_num
  rw [padicAbs, h]; norm_num

/-- **Remark 2.6.** For an integer `n`, `|n|₂ < 1` if and only if `n` is even. -/
theorem padicAbs_two_int_lt_one_iff (n : ℤ) : padicAbs 2 (n : ℚ) < 1 ↔ Even n := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicAbs, show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, Rat.cast_lt,
    padicNorm.int_lt_one_iff, Int.even_iff, Int.dvd_iff_emod_eq_zero]
  norm_num

/-!
## Extension to `ℝ` (Chevalley)

The proof of Monsky's theorem needs a non-archimedean absolute value on `ℝ` restricting
to the `p`-adic absolute value on `ℚ`; its existence is quoted in the paper from
Prestel--Engler, *Valued Fields*.
-/

/-- **Chevalley's extension theorem** (as quoted in the paper).  The `p`-adic absolute
value on `ℚ` extends to a non-archimedean absolute value `|.|'_p` on `ℝ`. -/
theorem exists_extension_of_padicAbs (p : ℕ) [Fact p.Prime] :
    ∃ v : FieldAbsoluteValue ℝ, IsNonarchimedean v ∧ ∀ q : ℚ, v (q : ℝ) = padicAbs p q :=
  Chevalley.exists_nonarchimedean_absoluteValue_real_extending_padicNorm p

end Monsky
