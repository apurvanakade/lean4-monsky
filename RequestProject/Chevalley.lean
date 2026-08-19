import Mathlib

/-!
# Chevalley's extension theorem

This file proves Chevalley's extension theorem, in the two forms that are relevant for the
paper *An Exposition of Monsky's Theorem*.

## What Mathlib already provides

Mathlib does not contain a result named after Chevalley in this context, but it does contain
the key ingredient, in the language of local subrings ordered by *domination*:

* `LocalSubring.exists_le_valuationSubring` (Stacks 00IA): every local subring of a field is
  dominated by a valuation subring;
* `IsLocalRing.exists_factor_valuationRing`: a ring homomorphism from a local ring to a field
  factors through a valuation subring by a local homomorphism;
* `LocalSubring.isMax_iff` / `ValuationSubring.isMax_toLocalSubring`: the valuation subrings are
  exactly the maximal local subrings for the domination order.

## Main results

* `ValuationSubring.exists_comap_eq`: **Chevalley's extension theorem** for Krull valuations.
  If `f : K →+* L` is a homomorphism of fields and `A` is a valuation subring of `K`, then there
  is a valuation subring `B` of `L` with `B.comap f = A`; that is, every valuation of `K` extends
  to a valuation of `L`.
* `exists_nonarchimedean_absoluteValue_real_extending_padicNorm`: the rank-one version needed in
  the paper.  There is a non-archimedean (real-valued) absolute value on `ℝ` restricting to the
  `p`-adic absolute value on `ℚ`.

The second result is *not* a formal consequence of the first: a Krull valuation extending the
`p`-adic valuation to `ℝ` need not have rank one, hence need not come from a real-valued absolute
value.  It is proved here instead by embedding `ℝ`, as an abstract field, into the algebraic
closure `PadicAlgCl p` of `ℚ_[p]` (this uses the classification of algebraically closed fields:
both `ℂ` and `PadicAlgCl p` are algebraically closed of characteristic zero and of cardinality
`𝔠`), and pulling back the `p`-adic norm.
-/

open Cardinal

namespace Chevalley

/-!
## Chevalley's extension theorem for Krull valuations
-/

section KrullValuation

variable {K L : Type*} [Field K] [Field L]

/-- The subring underlying a valuation subring `A` of `K` is contained in the contraction of any
valuation subring `B` of `L` containing the image of `A`. -/
theorem le_comap_toSubring (f : K →+* L) (A : ValuationSubring K) (B : ValuationSubring L)
    (hB : ∀ x : A, f x ∈ B.toSubring) : A.toSubring ≤ (B.comap f).toSubring :=
  fun x hx => hB ⟨x, hx⟩

/-- If `A → B` is a local homomorphism, then so is the inclusion of `A` into the contraction
`B.comap f`: this is the domination relation `A ≤ B.comap f` of local subrings. -/
theorem toLocalSubring_le_comap (f : K →+* L) (A : ValuationSubring K) (B : ValuationSubring L)
    (hB : ∀ x : A, f x ∈ B.toSubring)
    (hlocal : IsLocalHom ((f.comp A.subtype).codRestrict B.toSubring hB)) :
    A.toLocalSubring ≤ (B.comap f).toLocalSubring := by
  refine ⟨le_comap_toSubring f A B hB, ⟨fun a ha => ?_⟩⟩
  refine hlocal.1 a ?_
  exact ha.map (f.restrict (B.comap f).toSubring B.toSubring fun _ hx => hx)

/-- **Chevalley's extension theorem.**  Let `f : K →+* L` be a homomorphism of fields and let `A`
be a valuation subring of `K` (equivalently, a Krull valuation on `K`).  Then `A` is the
contraction of a valuation subring `B` of `L`: every valuation of `K` extends to a valuation of an
arbitrary field extension `L` of `K`. -/
theorem _root_.ValuationSubring.exists_comap_eq (f : K →+* L) (A : ValuationSubring K) :
    ∃ B : ValuationSubring L, B.comap f = A := by
  obtain ⟨B, hB, hlocal⟩ :=
    IsLocalRing.exists_factor_valuationRing (R := A) (K := L) (f.comp A.subtype)
  refine ⟨B, ?_⟩
  have hdom : A.toLocalSubring ≤ (B.comap f).toLocalSubring :=
    toLocalSubring_le_comap f A B hB hlocal
  have h := A.isMax_toLocalSubring.eq_of_le hdom
  exact ValuationSubring.toSubring_injective (congrArg LocalSubring.toSubring h).symm

/-- Membership form of Chevalley's extension theorem: the extended valuation subring `B` of `L`
contracts to `A`, i.e. for `x : K` we have `x ∈ A ↔ f x ∈ B`. -/
theorem exists_valuationSubring_mem_iff (f : K →+* L) (A : ValuationSubring K) :
    ∃ B : ValuationSubring L, ∀ x : K, x ∈ A ↔ f x ∈ B := by
  obtain ⟨B, hB⟩ := A.exists_comap_eq f
  exact ⟨B, fun x => by rw [← hB]; exact Iff.rfl⟩

end KrullValuation

/-!
## Cardinality of `ℚ_[p]` and of the algebraic closure of `ℚ_[p]`
-/

section Cardinality

variable (p : ℕ) [Fact p.Prime]

/-- `ℚ_[p]` is a quotient of a set of sequences of rationals, so it has cardinality at most `𝔠`. -/
theorem Padic.cardinalMk_le_continuum : #ℚ_[p] ≤ continuum := by
  have h : #ℚ_[p] ≤ #(CauSeq ℚ (padicNorm p)) :=
    Cardinal.mk_le_of_surjective (f := fun x : CauSeq ℚ (padicNorm p) => (⟦x⟧ : ℚ_[p]))
      fun y => Quotient.exists_rep y
  have h2 : #(CauSeq ℚ (padicNorm p)) ≤ #(ℕ → ℚ) :=
    Cardinal.mk_le_of_injective (f := fun x => (x : ℕ → ℚ)) fun _ _ hab => Subtype.ext hab
  have h3 : #(ℕ → ℚ) = continuum := by rw [Cardinal.mk_arrow]; simp
  exact h.trans (h2.trans h3.le)

/-- `ℚ_[p]` is a complete metric space without isolated points, hence has cardinality at least
`𝔠`. -/
theorem Padic.continuum_le_cardinalMk : continuum ≤ #ℚ_[p] := by
  obtain ⟨f, -, -, hinj⟩ :=
    (PerfectSpace.univ_perfect (α := ℚ_[p])).exists_nat_bool_injection Set.univ_nonempty
  simpa [Cardinal.mk_arrow] using Cardinal.mk_le_of_injective hinj

/-- The field of `p`-adic numbers has the cardinality of the continuum. -/
theorem Padic.cardinalMk_eq_continuum : #ℚ_[p] = continuum :=
  le_antisymm (Padic.cardinalMk_le_continuum p) (Padic.continuum_le_cardinalMk p)

/-- An algebraic closure of `ℚ_[p]` has the cardinality of the continuum. -/
theorem PadicAlgCl.cardinalMk_eq_continuum : #(PadicAlgCl p) = continuum := by
  refine le_antisymm ?_ ?_
  · have h := Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)
    rw [Padic.cardinalMk_eq_continuum] at h
    simpa [Cardinal.aleph0_le_continuum, max_eq_left] using h
  · rw [← Padic.cardinalMk_eq_continuum p]
    exact Cardinal.mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective

end Cardinality

/-!
## Embedding `ℝ` into an algebraically closed `p`-adic field
-/

section Embedding

variable (p : ℕ) [Fact p.Prime]

/-- `ℂ` and the algebraic closure of `ℚ_[p]` are isomorphic as abstract fields: both are
algebraically closed of characteristic zero and of cardinality `𝔠`. -/
theorem nonempty_ringEquiv_complex_padicAlgCl : Nonempty (ℂ ≃+* PadicAlgCl p) := by
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := ℂ) (L := PadicAlgCl p) ?_ ?_
  · rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  · rw [← Cardinal.eq, Cardinal.mk_complex, PadicAlgCl.cardinalMk_eq_continuum]

/-- `ℝ` embeds, as an abstract field, into the algebraic closure of `ℚ_[p]`. -/
theorem nonempty_ringHom_real_padicAlgCl : Nonempty (ℝ →+* PadicAlgCl p) := by
  obtain ⟨e⟩ := nonempty_ringEquiv_complex_padicAlgCl p
  exact ⟨(e : ℂ →+* PadicAlgCl p).comp Complex.ofRealHom⟩

end Embedding

/-!
## The rank-one extension theorem used in the paper
-/

section RankOne

variable (p : ℕ) [Fact p.Prime]

/-- Pulling back the `p`-adic norm of `PadicAlgCl p` along a field embedding of `ℝ` gives a
non-archimedean absolute value on `ℝ` which restricts to the `p`-adic absolute value on `ℚ`. -/
theorem exists_absoluteValue_of_ringHom (f : ℝ →+* PadicAlgCl p) :
    ∃ v : AbsoluteValue ℝ ℝ, IsNonarchimedean v ∧ ∀ q : ℚ, v (q : ℝ) = padicNorm p q := by
  have hinj : Function.Injective f := f.injective
  refine ⟨(NormedField.toAbsoluteValue (PadicAlgCl p)).comp hinj, ?_, ?_⟩
  · intro x y
    have h : ‖f x + f y‖ ≤ max ‖f x‖ ‖f y‖ := PadicAlgCl.isNonarchimedean p _ _
    show ‖f (x + y)‖ ≤ max ‖f x‖ ‖f y‖
    rwa [map_add]
  · intro q
    have h1 : f (q : ℝ) = ((q : ℚ_[p]) : PadicAlgCl p) := by
      rw [show ((q : ℚ_[p]) : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (q : ℚ_[p]) from rfl,
        map_ratCast, map_ratCast]
    show ‖f (q : ℝ)‖ = _
    rw [h1, PadicAlgCl.norm_extends, Padic.eq_padicNorm]

/-- **Chevalley's extension theorem, rank-one form for `ℚ ⊆ ℝ`.**  There is a non-archimedean
absolute value on `ℝ` whose restriction to `ℚ` is the `p`-adic absolute value. -/
theorem exists_nonarchimedean_absoluteValue_real_extending_padicNorm :
    ∃ v : AbsoluteValue ℝ ℝ, IsNonarchimedean v ∧ ∀ q : ℚ, v (q : ℝ) = padicNorm p q := by
  obtain ⟨f⟩ := nonempty_ringHom_real_padicAlgCl p
  exact exists_absoluteValue_of_ringHom p f

end RankOne

end Chevalley
