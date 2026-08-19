import Mathlib
import RequestProject.Sperner

/-!
# Areas of plane triangles

This file provides the geometric measure theory needed for Section 4 of the paper
*An Exposition of Monsky's Theorem*: the area of a triangle in the plane, computed by
the determinant formula, is its Lebesgue measure, and the areas of the elementary
simplices of a triangulation add up to the measure of the triangulated region.

* `Monsky.Pt2`, `Monsky.pt`, `Monsky.PlaneTriangle` -- the plane, its points and its
  triangles, in the simplex vocabulary of `RequestProject.Sperner`;
* `Monsky.det2`, `Monsky.area` -- the determinant `det (b - a, c - a)` and the area
  `|det| / 2` of a triangle;
* `Monsky.volume_solid` -- the area of a triangle is the Lebesgue measure of the solid
  triangle;
* `Monsky.volume_eq_sum_of_triangulation` -- the measures of the elementary simplices of
  a triangulation of `R` add up to the measure of `R`.
-/

namespace Monsky

open scoped Classical

open Affine Sperner MeasureTheory

/-- A point of the plane, in the simplex vocabulary of `RequestProject.Sperner`. -/
abbrev Pt2 : Type := Sperner.Pt 2

/-- The point of the plane with coordinates `(x, y)`. -/
def pt (x y : ℝ) : Pt2 := ![x, y]

/-- A triangle of the plane: a `2`-simplex of `ℝ²`. -/
abbrev PlaneTriangle : Type := Simplex ℝ Pt2 2

/-- The determinant `det (b - a, c - a)`, twice the signed area of the triangle
`a b c`. -/
def det2 (a b c : Pt2) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1)

/-- The area of a plane triangle, computed from the determinant formula
`area T = |det (b - a, c - a)| / 2`, where `a`, `b`, `c` are its three vertices. -/
noncomputable def area (T : PlaneTriangle) : ℝ :=
  |(T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1) -
      (T.points 2 0 - T.points 0 0) * (T.points 1 1 - T.points 0 1)| / 2

theorem area_eq_det2 (T : PlaneTriangle) :
    area T = |det2 (T.points 0) (T.points 1) (T.points 2)| / 2 := rfl

theorem area_nonneg (T : PlaneTriangle) : 0 ≤ area T := by
  rw [area_eq_det2]
  positivity

/-!
## The standard triangle
-/

/-- The standard triangle, with vertices `(0,0)`, `(1,0)` and `(0,1)`. -/
def stdTri : Set Pt2 := {q | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1}

theorem convex_stdTri : Convex ℝ stdTri := by
  rintro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith

/-- The standard triangle is the convex hull of `(0,0)`, `(1,0)` and `(0,1)`. -/
theorem convexHull_stdTri :
    convexHull ℝ ({pt 0 0, pt 1 0, pt 0 1} : Set Pt2) = stdTri := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ convex_stdTri
    rintro q (rfl | rfl | rfl) <;> exact ⟨by simp [pt], by simp [pt], by simp [pt]⟩
  · intro q hq
    obtain ⟨hq0, hq1, hq2⟩ := hq
    have hzero : pt 0 0 ∈ convexHull ℝ ({pt 0 0, pt 1 0, pt 0 1} : Set Pt2) :=
      subset_convexHull _ _ (by simp)
    have he0 : pt 1 0 ∈ convexHull ℝ ({pt 0 0, pt 1 0, pt 0 1} : Set Pt2) :=
      subset_convexHull _ _ (by simp)
    have he1 : pt 0 1 ∈ convexHull ℝ ({pt 0 0, pt 1 0, pt 0 1} : Set Pt2) :=
      subset_convexHull _ _ (by simp)
    have hconv : Convex ℝ (convexHull ℝ ({pt 0 0, pt 1 0, pt 0 1} : Set Pt2)) :=
      convex_convexHull _ _
    rcases eq_or_lt_of_le (by linarith : (0:ℝ) ≤ q 0 + q 1) with hs | hs
    · have h0 : q 0 = 0 := by linarith
      have h1 : q 1 = 0 := by linarith
      have : q = pt 0 0 := by ext i; fin_cases i <;> simp [pt, h0, h1]
      rw [this]; exact hzero
    · set s := q 0 + q 1 with hsdef
      have hsne : s ≠ 0 := ne_of_gt hs
      have hw : (q 0 / s) • pt 1 0 + (q 1 / s) • pt 0 1 ∈
          convexHull ℝ ({pt 0 0, pt 1 0, pt 0 1} : Set Pt2) :=
        hconv he0 he1 (div_nonneg hq0 hs.le) (div_nonneg hq1 hs.le)
          (by rw [← add_div, ← hsdef]; exact div_self hsne)
      have h := hconv hzero hw (a := 1 - s) (b := s) (by linarith) (le_of_lt hs) (by ring)
      have e : (1 - s) • pt 0 0 + s • ((q 0 / s) • pt 1 0 + (q 1 / s) • pt 0 1) = q := by
        ext i
        fin_cases i <;> simp [pt] <;> field_simp
      rwa [e] at h

theorem measurableSet_stdTri : MeasurableSet stdTri := by
  have : IsClosed stdTri := by
    have h0 : Continuous fun q : Pt2 => q 0 := continuous_apply 0
    have h1 : Continuous fun q : Pt2 => q 1 := continuous_apply 1
    exact (isClosed_le continuous_const h0).inter
      ((isClosed_le continuous_const h1).inter (isClosed_le (h0.add h1) continuous_const))
  exact this.measurableSet

/-- The standard triangle has area `1 / 2`. -/
theorem volume_stdTri : volume stdTri = ENNReal.ofReal (1 / 2) := by
  have hprod : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    apply IsClosed.measurableSet
    apply IsClosed.inter (isClosed_le continuous_const continuous_fst)
    exact IsClosed.inter (isClosed_le continuous_const continuous_snd)
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  have hpre : stdTri =
      (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    ext q; simp [stdTri, MeasurableEquiv.finTwoArrow]
  rw [hpre, (volume_preserving_finTwoArrow ℝ).measure_preimage hprod.nullMeasurableSet]
  -- the two-dimensional computation
  rw [Measure.volume_eq_prod, Measure.prod_apply hprod]
  have hslice : ∀ x : ℝ,
      volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1})
        = Set.indicator (Set.Ici (0:ℝ)) (fun x => ENNReal.ofReal (1 - x)) x := by
    intro x
    by_cases h : 0 ≤ x
    · have he : (Prod.mk x ⁻¹' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1})
          = Set.Icc 0 (1 - x) := by
        ext y; simp [Set.mem_Icc, h]; intro _; constructor <;> intro <;> linarith
      rw [he, Real.volume_Icc, Set.indicator_of_mem (by simpa using h)]
      norm_num
    · have he : (Prod.mk x ⁻¹' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}) = ∅ := by
        ext y; simp [h]
      rw [he, Set.indicator_of_notMem (by simpa using h)]
      simp
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ici]
  have h1 : ∫⁻ x in Set.Ici (0:ℝ), ENNReal.ofReal (1 - x)
      = ∫⁻ x in Set.Icc (0:ℝ) 1, ENNReal.ofReal (1 - x) := by
    rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Icc]
    congr 1
    ext x
    by_cases h0 : (0:ℝ) ≤ x
    · by_cases h1 : x ≤ 1
      · rw [Set.indicator_of_mem (by simpa using h0),
          Set.indicator_of_mem (by simp [Set.mem_Icc, h0, h1])]
      · rw [Set.indicator_of_mem (by simpa using h0),
          Set.indicator_of_notMem (by simp [Set.mem_Icc]; intro; linarith)]
        simp [ENNReal.ofReal_eq_zero]; linarith
    · rw [Set.indicator_of_notMem (by simpa using h0),
        Set.indicator_of_notMem (by simp [Set.mem_Icc]; intro h; exact absurd h h0)]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id]
    simp [integral_id]
    norm_num
  · exact (continuous_const.sub continuous_id).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp only [Set.mem_Icc] at hx
    show (0:ℝ) ≤ 1 - x
    linarith [hx.2]

/-!
## The area of a triangle is its Lebesgue measure
-/

/-- The linear map taking the standard triangle to the triangle `T` (up to the
translation by its first vertex). -/
noncomputable def triLin (T : PlaneTriangle) : Pt2 →ₗ[ℝ] Pt2 :=
  Matrix.toLin' !![T.points 1 0 - T.points 0 0, T.points 2 0 - T.points 0 0;
    T.points 1 1 - T.points 0 1, T.points 2 1 - T.points 0 1]

theorem det_triLin (T : PlaneTriangle) :
    LinearMap.det (triLin T) = det2 (T.points 0) (T.points 1) (T.points 2) := by
  rw [triLin, LinearMap.det_toLin', Matrix.det_fin_two_of, det2]

/-- The affine map taking the standard triangle onto the solid triangle `T`. -/
noncomputable def triAff (T : PlaneTriangle) : Pt2 →ᵃ[ℝ] Pt2 :=
  (AffineEquiv.constVAdd ℝ Pt2 (T.points 0)).toAffineMap.comp (triLin T).toAffineMap

theorem triAff_apply (T : PlaneTriangle) (x : Pt2) :
    triAff T x = T.points 0 + triLin T x := rfl

theorem triAff_image_stdTri (T : PlaneTriangle) : triAff T '' stdTri = solid T := by
  have hrange : Set.range T.points = ({T.points 0, T.points 1, T.points 2} : Set Pt2) := by
    ext q
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  rw [solid, hrange, ← convexHull_stdTri, AffineMap.image_convexHull]
  congr 1
  have h0 : triAff T (pt 0 0) = T.points 0 := by
    rw [triAff_apply]
    have : triLin T (pt 0 0) = 0 := by
      ext i
      fin_cases i <;>
        simp [triLin, pt, Matrix.toLin'_apply, Matrix.mulVec]
    rw [this, add_zero]
  have h1 : triAff T (pt 1 0) = T.points 1 := by
    rw [triAff_apply]
    ext i
    fin_cases i <;>
      simp [triLin, pt, Matrix.toLin'_apply]
  have h2 : triAff T (pt 0 1) = T.points 2 := by
    rw [triAff_apply]
    ext i
    fin_cases i <;>
      simp [triLin, pt, Matrix.toLin'_apply]
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, h0, h1, h2]

/-- **The area of a triangle is its Lebesgue measure.** -/
theorem volume_solid (T : PlaneTriangle) :
    volume (solid T) = ENNReal.ofReal (area T) := by
  rw [← triAff_image_stdTri T]
  have himg : triAff T '' stdTri = (fun x => T.points 0 + x) '' (triLin T '' stdTri) := by
    rw [← Set.image_comp]
    rfl
  rw [himg, Set.image_add_left, measure_preimage_add,
    Measure.addHaar_image_linearMap, volume_stdTri, det_triLin, area_eq_det2,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

/-!
## Additivity of the area over a triangulation
-/

theorem convex_solid {n k : ℕ} (S : Simplex ℝ (Pt n) k) : Convex ℝ (solid S) :=
  convex_convexHull _ _

theorem isCompact_solid {n k : ℕ} (S : Simplex ℝ (Pt n) k) : IsCompact (solid S) :=
  (Set.finite_range S.points).isCompact_convexHull

theorem measurableSet_solid {n k : ℕ} (S : Simplex ℝ (Pt n) k) :
    MeasurableSet (solid S) :=
  (isCompact_solid S).isClosed.measurableSet

theorem volume_interior_solid {n k : ℕ} (S : Simplex ℝ (Pt n) k) :
    volume (interior (solid S)) = volume (solid S) := by
  refine le_antisymm (measure_mono interior_subset) ?_
  have hsub : solid S ⊆ interior (solid S) ∪ frontier (solid S) := by
    intro x hx
    by_cases h : x ∈ interior (solid S)
    · exact Or.inl h
    · exact Or.inr ⟨subset_closure hx, h⟩
  calc volume (solid S) ≤ volume (interior (solid S) ∪ frontier (solid S)) :=
        measure_mono hsub
    _ ≤ volume (interior (solid S)) + volume (frontier (solid S)) := measure_union_le _ _
    _ = volume (interior (solid S)) := by
        rw [(convex_solid S).addHaar_frontier volume, add_zero]

/-- **Additivity of the area.** The measures of the elementary simplices of a
triangulation of `R` add up to the measure of `R`. -/
theorem volume_eq_sum_of_triangulation {n : ℕ} {R : Set (Pt n)} (t : Triangulation R) :
    volume R = ∑ i, volume (solid (t.cells i)) := by
  refine le_antisymm ?_ ?_
  · have hR : volume R = volume (⋃ i, solid (t.cells i)) := by rw [t.union_eq]
    calc volume R = volume (⋃ i, solid (t.cells i)) := hR
      _ ≤ ∑' i, volume (solid (t.cells i)) := measure_iUnion_le _
      _ = ∑ i, volume (solid (t.cells i)) := tsum_fintype _
  · have hdisj : Pairwise (Function.onFun Disjoint fun i => interior (solid (t.cells i))) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
      exact t.interiors_disjoint i j hij
    have hsub : (⋃ i, interior (solid (t.cells i))) ⊆ R := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨i, hi⟩ := hx
      rw [← t.union_eq]
      exact Set.mem_iUnion.2 ⟨i, interior_subset hi⟩
    calc ∑ i, volume (solid (t.cells i))
        = ∑ i, volume (interior (solid (t.cells i))) := by
          refine Finset.sum_congr rfl fun i _ => (volume_interior_solid _).symm
      _ = ∑' i, volume (interior (solid (t.cells i))) := (tsum_fintype _).symm
      _ = volume (⋃ i, interior (solid (t.cells i))) :=
          (measure_iUnion hdisj fun i => isOpen_interior.measurableSet).symm
      _ ≤ volume R := measure_mono hsub

end Monsky
