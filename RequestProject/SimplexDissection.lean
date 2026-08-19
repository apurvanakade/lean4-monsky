import RequestProject.Sperner

/-!
# Dissections of a region of `ℝⁿ` into simplices

This file develops the vocabulary and the basic machinery needed for the
generalizations of Monsky's theorem formalised in `RequestProject/Generalizations.lean`:

* `Monsky.SimplexDissection n R` -- a dissection of a region `R ⊆ ℝⁿ` into finitely
  many nondegenerate `n`-simplices with pairwise disjoint interiors (the
  `n`-dimensional analogue of Definition 3.1 of the paper), and
  `Monsky.SimplexDissection.IsEqui`, the condition that all of its simplices have the
  same volume;
* the *standard simplex* `Monsky.deltaSet n = {x | 0 ≤ x ∧ ∑ x ≤ 1}` and the description
  of an arbitrary simplex as the image of the standard one under an invertible affine
  map `x ↦ v + M x` (`Monsky.affSimplex`);
* the volume of a simplex, `Monsky.volume_solid_affSimplex`;
* the *refinement* lemma `Monsky.SimplexDissection.exists_of_mul`: an equidissection
  into `m` simplices can be refined into an equidissection into `m * k` simplices, by
  cutting each simplex into `k` pieces of equal volume along one of its edges.
-/

namespace Monsky

open scoped Classical

open Affine Sperner MeasureTheory Matrix

variable {n : ℕ}

/-! ## Dissections -/

/-- A dissection of a region `R ⊆ ℝⁿ` into `m` nondegenerate simplices with pairwise
disjoint interiors: the `n`-dimensional analogue of Definition 3.1.  Nondegeneracy is
automatic, since the vertices of an `Affine.Simplex` are affinely independent. -/
structure SimplexDissection (n : ℕ) (R : Set (Pt n)) where
  /-- The number of simplices of the dissection. -/
  m : ℕ
  /-- The simplices of the dissection. -/
  cells : Fin m → Simplex ℝ (Pt n) n
  /-- The simplices cover `R`. -/
  union_eq : (⋃ i, solid (cells i)) = R
  /-- The interiors of two distinct simplices are disjoint. -/
  interiors_disjoint :
    ∀ i j, i ≠ j → interior (solid (cells i)) ∩ interior (solid (cells j)) = ∅

namespace SimplexDissection

variable {R : Set (Pt n)}

/-- A simplex dissection is an *equidissection* when all of its simplices have the same
volume. -/
def IsEqui (D : SimplexDissection n R) : Prop :=
  ∀ i j, volume (solid (D.cells i)) = volume (solid (D.cells j))

end SimplexDissection

/-! ## The standard simplex and affine images of it -/

/-- The affine map `x ↦ v + M x` of `ℝⁿ`. -/
def affPt (v : Pt n) (M : Matrix (Fin n) (Fin n) ℝ) (x : Pt n) : Pt n := v + M.mulVec x

/-- The `n + 1` points `v, v + M e₀, …, v + M eₙ₋₁`: the images of the vertices of the
standard simplex under the affine map `affPt v M`. -/
def affPoints (v : Pt n) (M : Matrix (Fin n) (Fin n) ℝ) : Fin (n + 1) → Pt n :=
  fun j => Fin.cases v (fun i => v + Mᵀ i) j

/-- The standard simplex `Δⁿ = {x | 0 ≤ xⱼ, ∑ xⱼ ≤ 1}` of `ℝⁿ`. -/
def deltaSet (n : ℕ) : Set (Pt n) := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}

theorem affPoints_zero (v : Pt n) (M : Matrix (Fin n) (Fin n) ℝ) :
    affPoints v M 0 = v := rfl

theorem affPoints_succ (v : Pt n) (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    affPoints v M i.succ = v + Mᵀ i := rfl

theorem affPoints_eq (v : Pt n) (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin (n + 1)) :
    affPoints v M j = v + Fin.cases 0 (fun i => Mᵀ i) j := by
  refine Fin.cases ?_ ?_ j <;> simp [affPoints]

theorem sum_smul_col (M : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    ∑ i, g i • (Mᵀ i) = M.mulVec g := by
  funext a
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem mulVec_injective_of_det_ne_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0) :
    Function.Injective M.mulVec := by
  rw [Matrix.mulVec_injective_iff, Matrix.linearIndependent_cols_iff_isUnit]
  exact (isUnit_iff_isUnit_det M).2 (Ne.isUnit hM)

/-- The points `affPoints v M` are affinely independent as soon as `M` is invertible. -/
theorem affineIndependent_affPoints {v : Pt n} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.det ≠ 0) : AffineIndependent ℝ (affPoints v M) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hvs
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hvs
  have hsplit : ∑ j, w j • affPoints v M j
      = (∑ j, w j) • v + M.mulVec (fun i => w i.succ) := by
    simp only [affPoints_eq, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      ← sum_smul_col]
    congr 1
    rw [Fin.sum_univ_succ]
    simp
  rw [hsplit, hw, zero_smul, zero_add] at hvs
  have hg : (fun i => w i.succ) = (0 : Fin n → ℝ) := by
    apply mulVec_injective_of_det_ne_zero hM
    simpa using hvs
  intro j
  refine Fin.cases ?_ ?_ j
  · have h1 : ∑ j, w j = w 0 + ∑ i : Fin n, w i.succ := Fin.sum_univ_succ w
    have h2 : ∑ i : Fin n, w i.succ = 0 := by simp [congrFun hg]
    rw [hw, h2] at h1
    linarith
  · intro i; exact congrFun hg i

/-- The simplex with vertices `v, v + M e₀, …, v + M eₙ₋₁`, for `M` invertible. -/
def affSimplex (v : Pt n) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) :
    Simplex ℝ (Pt n) n :=
  ⟨affPoints v M, affineIndependent_affPoints hM⟩

/-- The affine map `x ↦ v + M x` as a bundled affine map. -/
def affMap (v : Pt n) (M : Matrix (Fin n) (Fin n) ℝ) : Pt n →ᵃ[ℝ] Pt n where
  toFun := affPt v M
  linear := Matrix.mulVecLin M
  map_vadd' := by
    intro p q
    simp [affPt, Matrix.mulVec_add]
    abel

theorem affPt_comp (v w : Pt n) (M L : Matrix (Fin n) (Fin n) ℝ) (x : Pt n) :
    affPt (affPt v M w) (M * L) x = affPt v M (affPt w L x) := by
  simp only [affPt, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
  abel

theorem range_affPoints (v : Pt n) (M : Matrix (Fin n) (Fin n) ℝ) :
    Set.range (affPoints v M) = affPt v M '' Set.range (affPoints (0 : Pt n) 1) := by
  rw [← Set.range_comp]
  congr 1
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [affPoints, affPt]
  · intro i
    simp only [Function.comp_apply, affPoints_succ, affPt, zero_add]
    congr 1
    funext a
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply, Matrix.transpose_apply, eq_comm]

/-- The convex hull of the vertices of the standard simplex is the standard simplex. -/
theorem convexHull_range_affPoints_one :
    convexHull ℝ (Set.range (affPoints (0 : Pt n) 1)) = deltaSet n := by
  have hv : ∀ i : Fin n, affPoints (0 : Pt n) 1 i.succ = Pi.single i 1 := by
    intro i; funext a
    simp [affPoints, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hconv : Convex ℝ (deltaSet n) := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun j => ?_, ?_⟩
    · have := hx.1 j; have := hy.1 j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    · have hsum : ∑ j, (a • x + b • y) j = a * (∑ j, x j) + b * (∑ j, y j) := by
        simp [Finset.mul_sum, Finset.sum_add_distrib]
      rw [hsum]
      nlinarith [hx.2, hy.2, hx.1, hy.1]
  apply Set.Subset.antisymm
  · apply convexHull_min _ hconv
    rintro _ ⟨j, rfl⟩
    refine Fin.cases ?_ ?_ j
    · exact ⟨fun _ => le_refl 0, by simp [affPoints]⟩
    · intro i
      rw [hv i]
      refine ⟨fun a => ?_, ?_⟩
      · simp only [Pi.single_apply]; positivity
      · simp
  · intro x hx
    set w : Fin (n + 1) → ℝ := fun j => Fin.cases (1 - ∑ i, x i) (fun i => x i) j with hw
    have hsum : ∑ j, w j = 1 := by
      rw [Fin.sum_univ_succ]; simp [hw]
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ w j := by
      intro j _
      refine Fin.cases ?_ ?_ j
      · simpa [hw] using hx.2
      · intro i; simpa [hw] using hx.1 i
    have hz : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
        affPoints (0 : Pt n) 1 j ∈ Set.range (affPoints (0 : Pt n) 1) := fun j _ => ⟨j, rfl⟩
    have key := Finset.centerMass_mem_convexHull (R := ℝ) (Finset.univ : Finset (Fin (n + 1)))
      hnn (by rw [hsum]; norm_num) hz
    have hcm : (Finset.univ : Finset (Fin (n + 1))).centerMass w (affPoints (0 : Pt n) 1) = x := by
      rw [Finset.centerMass, hsum, Fin.sum_univ_succ]
      simp only [hw, Fin.cases_succ, Fin.cases_zero, affPoints_zero, smul_zero, zero_add, inv_one,
        one_smul]
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          x i • affPoints (0 : Pt n) 1 i.succ = Pi.single i (x i) := by
        intro i _; rw [hv i]; funext a; by_cases h : i = a <;> simp [Pi.single_apply, h]
      rw [Finset.sum_congr rfl hterm]
      exact Finset.univ_sum_single x
    rwa [hcm] at key

/-- The solid simplex spanned by `affSimplex v M` is the image of the standard simplex
under the affine map `x ↦ v + M x`. -/
theorem solid_affSimplex (v : Pt n) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) :
    solid (affSimplex v M hM) = affPt v M '' deltaSet n := by
  have h1 : solid (affSimplex v M hM) = convexHull ℝ (Set.range (affPoints v M)) := rfl
  rw [h1, range_affPoints, ← convexHull_range_affPoints_one]
  exact (AffineMap.image_convexHull (affMap v M) _).symm

theorem det_mulVecLin (M : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.det (Matrix.mulVecLin M) = M.det := by
  rw [← Matrix.toLin'_apply', LinearMap.det_toLin']

theorem volume_affPt_image (v : Pt n) (M : Matrix (Fin n) (Fin n) ℝ) (s : Set (Pt n)) :
    volume (affPt v M '' s) = ENNReal.ofReal |M.det| * volume s := by
  have h1 : affPt v M '' s = (fun x => v + x) '' (Matrix.mulVecLin M '' s) := by
    rw [← Set.image_comp]; rfl
  rw [h1, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    det_mulVecLin]

/-- The volume of a simplex `affSimplex v M`: `|det M|` times the volume of the standard
simplex. -/
theorem volume_solid_affSimplex (v : Pt n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.det ≠ 0) :
    volume (solid (affSimplex v M hM)) = ENNReal.ofReal |M.det| * volume (deltaSet n) := by
  rw [solid_affSimplex, volume_affPt_image]

theorem continuous_affPt (v : Pt n) (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (affPt v M) :=
  continuous_const.add (Matrix.mulVecLin M).continuous_of_finiteDimensional

/-- For `M` invertible, `x ↦ v + M x` is a homeomorphism of `ℝⁿ`. -/
noncomputable def affHomeomorph (v : Pt n) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) :
    Pt n ≃ₜ Pt n where
  toFun := affPt v M
  invFun := fun y => M⁻¹.mulVec (y - v)
  left_inv := by
    intro x
    simp only [affPt, add_sub_cancel_left, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M (Ne.isUnit hM), Matrix.one_mulVec]
  right_inv := by
    intro y
    simp only [affPt, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (Ne.isUnit hM),
      Matrix.one_mulVec, add_sub_cancel]
  continuous_toFun := continuous_affPt v M
  continuous_invFun :=
    ((Matrix.mulVecLin M⁻¹).continuous_of_finiteDimensional).comp
      (continuous_id.sub continuous_const)

theorem image_interior_affPt (v : Pt n) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0)
    (s : Set (Pt n)) : affPt v M '' interior s = interior (affPt v M '' s) :=
  (affHomeomorph v M hM).image_interior s

theorem affPt_injective {v : Pt n} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0) :
    Function.Injective (affPt v M) := by
  intro x y h
  exact mulVec_injective_of_det_ne_zero hM (add_left_cancel h)

/-! ## Every simplex is an affine image of the standard simplex -/

/-- The matrix whose columns are the edge vectors `Sⱼ₊₁ - S₀` of a simplex `S`. -/
def simplexMatrix (S : Simplex ℝ (Pt n) n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => S.points j.succ i - S.points 0 i

theorem affPoints_simplexMatrix (S : Simplex ℝ (Pt n) n) :
    affPoints (S.points 0) (simplexMatrix S) = S.points := by
  funext j
  refine Fin.cases ?_ ?_ j
  · rfl
  · intro i
    rw [affPoints_succ]
    funext a
    simp [simplexMatrix, Matrix.transpose_apply]

theorem det_simplexMatrix_ne_zero (S : Simplex ℝ (Pt n) n) :
    (simplexMatrix S).det ≠ 0 := by
  intro hdet
  set M := simplexMatrix S with hM
  have hninj : ¬ Function.Injective M.mulVec := by
    rw [Matrix.mulVec_injective_iff, Matrix.linearIndependent_cols_iff_isUnit]
    intro hu
    exact ((isUnit_iff_isUnit_det M).1 hu).ne_zero hdet
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, M.mulVec a = M.mulVec b ∧ a ≠ b := by
    by_contra hcon
    push_neg at hcon
    exact hninj fun a b h => hcon a b h
  set g : Pt n := a - b with hg
  have hg0 : M.mulVec g = 0 := by
    rw [hg, Matrix.mulVec_sub, hab, sub_self]
  have hgne : g ≠ 0 := sub_ne_zero.2 hne
  -- build a nontrivial affine dependence among the vertices of `S`
  set w : Fin (n + 1) → ℝ := fun j => Fin.cases (-∑ i, g i) (fun i => g i) j with hw
  have hwsum : ∑ j, w j = 0 := by
    rw [Fin.sum_univ_succ]; simp [hw]
  have hcomb : Finset.univ.weightedVSub S.points w = (0 : Pt n) := by
    rw [Finset.weightedVSub_eq_linear_combination _ hwsum]
    rw [← affPoints_simplexMatrix S]
    have hsplit : ∑ j, w j • affPoints (S.points 0) M j
        = (∑ j, w j) • S.points 0 + M.mulVec (fun i => w i.succ) := by
      simp only [affPoints_eq, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
        ← sum_smul_col]
      congr 1
      rw [Fin.sum_univ_succ]
      simp
    rw [hsplit, hwsum, zero_smul, zero_add]
    have : (fun i => w i.succ) = g := by funext i; simp [hw]
    rw [this, hg0]
  have := (affineIndependent_iff_of_fintype ℝ S.points).1 S.independent w hwsum hcomb
  apply hgne
  funext i
  simpa [hw] using this i.succ

/-- Every simplex is the image of the standard simplex under an invertible affine map. -/
theorem solid_eq_affSimplex (S : Simplex ℝ (Pt n) n) :
    solid S = solid (affSimplex (S.points 0) (simplexMatrix S)
      (det_simplexMatrix_ne_zero S)) := by
  have : (affSimplex (S.points 0) (simplexMatrix S) (det_simplexMatrix_ne_zero S)).points
      = S.points := affPoints_simplexMatrix S
  unfold solid
  rw [this]

/-! ## An affine hyperplane has empty interior -/

theorem interior_eq_empty_of_linear_eq {s : Set (Pt n)} (f : Pt n →ₗ[ℝ] ℝ) (c : ℝ)
    (d : Pt n) (hd : f d ≠ 0) (hs : ∀ y ∈ s, f y = c) : interior s = ∅ := by
  by_contra h
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 h
  have hcont : Continuous fun t : ℝ => y + t • d := by fun_prop
  have hpre : (fun t : ℝ => y + t • d) ⁻¹' interior s ∈ nhds (0 : ℝ) := by
    apply hcont.continuousAt.preimage_mem_nhds
    simpa using (isOpen_interior.mem_nhds hy)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have ht : (ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : (0:ℝ) < ε / 2)]
    linarith
  have hmem := hball ht
  have h1 : f (y + (ε / 2) • d) = c := hs _ (interior_subset hmem)
  have h2 : f y = c := hs _ (interior_subset hy)
  rw [map_add, map_smul, h2, smul_eq_mul] at h1
  have : (ε / 2) * f d = 0 := by linarith
  rcases mul_eq_zero.1 this with h' | h'
  · linarith
  · exact hd h'

/-! ## Cutting a simplex into `k` pieces of equal volume -/

/-- The linear part of the affine map cutting the standard simplex into its `i`-th piece
out of `k`: it fixes the basis vectors `e₁, …, eₙ₋₁` up to a shear and contracts the
first coordinate by `k`. -/
noncomputable def splitMatrix (n k i : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => if a.val = 0 then (if b.val = 0 then (k : ℝ)⁻¹ else -(i / k : ℝ))
    else (if a = b then 1 else 0)

/-- The translation part of the map cutting the standard simplex into its `i`-th piece
out of `k`. -/
noncomputable def splitVec (n k i : ℕ) : Pt n := fun a => if a.val = 0 then (i / k : ℝ) else 0

theorem det_splitMatrix {n k i : ℕ} (hn : 0 < n) :
    (splitMatrix n k i).det = ((k : ℝ)⁻¹) := by
  have htri : (splitMatrix n k i).BlockTriangular id := by
    intro a b hab
    have hab' : b.val < a.val := hab
    have ha : a.val ≠ 0 := by omega
    simp only [splitMatrix, ha, if_false]
    exact if_neg (by rintro rfl; exact lt_irrefl _ hab)
  rw [Matrix.det_of_upperTriangular htri, Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
  · simp [splitMatrix]
  · intro b _ hb
    have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [splitMatrix, hb0]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem det_splitMatrix_ne_zero {n k i : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (splitMatrix n k i).det ≠ 0 := by
  rw [det_splitMatrix hn]
  exact inv_ne_zero (Nat.cast_ne_zero.2 hk.ne')

/-- The `i`-th piece of the standard simplex, out of `k`. -/
noncomputable def deltaPiece (n k i : ℕ) : Set (Pt n) :=
  affPt (splitVec n k i) (splitMatrix n k i) '' deltaSet n

theorem split_apply_ne {n k i : ℕ} (hn : 0 < n) (x : Pt n) (a : Fin n) (ha : a ≠ ⟨0, hn⟩) :
    affPt (splitVec n k i) (splitMatrix n k i) x a = x a := by
  have ha' : a.val ≠ 0 := fun h => ha (Fin.ext h)
  simp only [affPt, Pi.add_apply, splitVec, ha', if_false, zero_add, Matrix.mulVec,
    dotProduct, splitMatrix]
  simp [ite_mul]

theorem split_apply_zero {n k i : ℕ} (hn : 0 < n) (x : Pt n) :
    affPt (splitVec n k i) (splitMatrix n k i) x ⟨0, hn⟩ =
      (i / k : ℝ) + (k : ℝ)⁻¹ * x ⟨0, hn⟩ - (i / k : ℝ) * (∑ b, x b - x ⟨0, hn⟩) := by
  have hrow : ∀ b : Fin n, splitMatrix n k i ⟨0, hn⟩ b
      = if b.val = 0 then (k : ℝ)⁻¹ else -(i / k : ℝ) := by
    intro b; simp [splitMatrix]
  have hvec : splitVec n k i ⟨0, hn⟩ = (i / k : ℝ) := by simp [splitVec]
  have hsum : (splitMatrix n k i).mulVec x ⟨0, hn⟩
      = ∑ b, (if b.val = 0 then (k : ℝ)⁻¹ else -(i / k : ℝ)) * x b := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun b _ => by rw [hrow b]
  simp only [affPt, Pi.add_apply, hvec, hsum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
  have h1 : ∀ b ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)),
      (if b.val = 0 then (k : ℝ)⁻¹ else -(i / k : ℝ)) * x b = -(i / k : ℝ) * x b := by
    intro b hb
    have hb0 : b.val ≠ 0 := fun h => (Finset.mem_erase.1 hb).1 (Fin.ext h)
    simp [hb0]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have h2 : ∑ b ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), x b = ∑ b, x b - x ⟨0, hn⟩ := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact Finset.add_sum_erase _ _ (Finset.mem_univ _)
  rw [h2]
  simp only [if_true]
  ring

theorem sum_erase_eq (f : Pt n) (a : Fin n) :
    ∑ b ∈ Finset.univ.erase a, f b = ∑ b, f b - f a := by
  rw [eq_sub_iff_add_eq, add_comm]
  exact Finset.add_sum_erase _ _ (Finset.mem_univ _)

theorem sum_congr_erase (f g : Pt n) (a : Fin n) (h : ∀ b, b ≠ a → f b = g b) :
    ∑ b, f b - f a = ∑ b, g b - g a := by
  rw [← sum_erase_eq, ← sum_erase_eq]
  exact Finset.sum_congr rfl fun b hb => h b (Finset.mem_erase.1 hb).1

/-- Membership in the `i`-th piece of the standard simplex, in terms of the barycentric
coordinates along the edge that is being cut. -/
theorem mem_deltaPiece_iff {n k i : ℕ} (hn : 0 < n) (hk : 0 < k) (hi : i < k) (y : Pt n) :
    y ∈ deltaPiece n k i ↔
      (∀ a, 0 ≤ y a) ∧
      (i : ℝ) * (1 - ∑ a, y a + y ⟨0, hn⟩) ≤ k * y ⟨0, hn⟩ ∧
      (k : ℝ) * y ⟨0, hn⟩ ≤ (i + 1) * (1 - ∑ a, y a + y ⟨0, hn⟩) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
  set i0 : Fin n := ⟨0, hn⟩ with hi0
  constructor
  · rintro ⟨x, hx, rfl⟩
    set S := ∑ a, x a with hS
    set s := 1 - S + x i0 with hs
    have hxne : ∀ a, a ≠ i0 → affPt (splitVec n k i) (splitMatrix n k i) x a = x a :=
      fun a ha => split_apply_ne hn x a ha
    have hy0 : affPt (splitVec n k i) (splitMatrix n k i) x i0
        = (i / k : ℝ) + (k : ℝ)⁻¹ * x i0 - (i / k : ℝ) * (S - x i0) := split_apply_zero hn x
    have hspos : 0 ≤ s := by
      have := hx.1 i0; have := hx.2; simp only [hs]; linarith
    have hky0 : (k : ℝ) * (affPt (splitVec n k i) (splitMatrix n k i) x i0) = i * s + x i0 := by
      rw [hy0]; field_simp; ring
    have hsum : (1 : ℝ) - ∑ a, affPt (splitVec n k i) (splitMatrix n k i) x a
        + affPt (splitVec n k i) (splitMatrix n k i) x i0 = s := by
      have := sum_congr_erase (affPt (splitVec n k i) (splitMatrix n k i) x) x i0
        (fun b hb => hxne b hb)
      simp only [hs]
      linarith
    refine ⟨fun a => ?_, ?_, ?_⟩
    · by_cases ha : a = i0
      · subst ha
        have hx0 := hx.1 i0
        nlinarith [hky0]
      · rw [hxne a ha]; exact hx.1 a
    · rw [hsum]
      nlinarith [hx.1 i0, hky0]
    · rw [hsum]
      have hx0 := hx.1 i0
      have hxs : x i0 ≤ s := by simp only [hs]; linarith [hx.2]
      nlinarith [hky0]
  · rintro ⟨hnn, hlow, hhigh⟩
    set s := 1 - ∑ a, y a + y i0 with hs
    have hspos : 0 ≤ s := by
      by_contra hcon
      push_neg at hcon
      have h1 : ((i : ℝ) + 1) * s < 0 := by nlinarith
      have := hnn i0
      nlinarith
    set x : Pt n := fun a => if a = i0 then (k : ℝ) * y i0 - i * s else y a with hx
    have hxi0 : x i0 = (k : ℝ) * y i0 - i * s := by simp [hx]
    have hxne : ∀ a, a ≠ i0 → x a = y a := by intro a ha; simp [hx, ha]
    have hsumx : ∑ a, x a - x i0 = 1 - s := by
      rw [sum_congr_erase x y i0 hxne]
      simp only [hs]; ring
    refine ⟨x, ⟨fun a => ?_, ?_⟩, ?_⟩
    · by_cases ha : a = i0
      · subst ha; rw [hxi0]; linarith
      · rw [hxne a ha]; exact hnn a
    · have hsx : ∑ a, x a = x i0 + (1 - s) := by linarith [hsumx]
      rw [hsx, hxi0]
      nlinarith
    · funext a
      by_cases ha : a = i0
      · subst ha
        rw [split_apply_zero hn x, hsumx, hxi0]
        field_simp
        ring
      · rw [split_apply_ne hn x a ha, hxne a ha]

theorem sVal_nonneg {n k i : ℕ} (hn : 0 < n) (hk : 0 < k) (hi : i < k) {y : Pt n}
    (hy : y ∈ deltaPiece n k i) : 0 ≤ 1 - ∑ a, y a + y ⟨0, hn⟩ := by
  obtain ⟨hnn, hlow, hhigh⟩ := (mem_deltaPiece_iff hn hk hi y).1 hy
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  by_contra hcon
  push_neg at hcon
  have h1 : ((i : ℝ) + 1) * (1 - ∑ a, y a + y ⟨0, hn⟩) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hcon
  nlinarith [hnn ⟨0, hn⟩, mul_nonneg hkpos.le (hnn ⟨0, hn⟩)]

theorem deltaPiece_subset {n k i : ℕ} (hn : 0 < n) (hk : 0 < k) (hi : i < k) :
    deltaPiece n k i ⊆ deltaSet n := by
  intro y hy
  obtain ⟨hnn, hlow, hhigh⟩ := (mem_deltaPiece_iff hn hk hi y).1 hy
  have hs := sVal_nonneg hn hk hi hy
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
  exact ⟨hnn, by nlinarith⟩

/-- The `k` pieces cover the standard simplex. -/
theorem iUnion_deltaPiece {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (⋃ i : Fin k, deltaPiece n k i) = deltaSet n := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun i => deltaPiece_subset hn hk i.isLt
  · intro y hy
    set s : ℝ := 1 - ∑ a, y a + y ⟨0, hn⟩ with hs
    have hy0 : 0 ≤ y ⟨0, hn⟩ := hy.1 ⟨0, hn⟩
    have hys : y ⟨0, hn⟩ ≤ s := by simp only [hs]; linarith [hy.2]
    have hspos : 0 ≤ s := le_trans hy0 hys
    rcases eq_or_lt_of_le hspos with hz | hpos
    · have hy00 : y ⟨0, hn⟩ = 0 := le_antisymm (by linarith [hys, hz.symm]) hy0
      refine Set.mem_iUnion.2 ⟨⟨0, hk⟩, ?_⟩
      rw [mem_deltaPiece_iff hn hk hk y, ← hs]
      exact ⟨hy.1, by rw [hy00]; simp, by rw [hy00, ← hz]; simp⟩
    · set t : ℝ := (k : ℝ) * y ⟨0, hn⟩ / s with ht
      have htnn : 0 ≤ t := by positivity
      have htk : t ≤ k := by
        rw [ht, div_le_iff₀ hpos]
        nlinarith
      set i : ℕ := min ⌊t⌋₊ (k - 1) with hidef
      have hik : i < k := by omega
      have hile : (i : ℝ) ≤ t := by
        rcases le_or_gt (⌊t⌋₊) (k - 1) with h | h
        · have hii : i = ⌊t⌋₊ := by omega
          rw [hii]
          exact Nat.floor_le htnn
        · have hii : i = k - 1 := by omega
          rw [hii]
          have h1 : (k : ℝ) ≤ t := by
            have hfl : (k : ℕ) ≤ ⌊t⌋₊ := by omega
            calc (k : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hfl
              _ ≤ t := Nat.floor_le htnn
          have h2 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
            have : (k - 1 : ℕ) ≤ k := Nat.sub_le _ _
            exact_mod_cast this
          linarith
      have hitop : t ≤ (i : ℝ) + 1 := by
        rcases le_or_gt (⌊t⌋₊) (k - 1) with h | h
        · have hii : i = ⌊t⌋₊ := by omega
          rw [hii]
          exact le_of_lt (Nat.lt_floor_add_one t)
        · have hii : i = k - 1 := by omega
          have h1 : (k : ℝ) ≤ t := by
            have hfl : (k : ℕ) ≤ ⌊t⌋₊ := by omega
            calc (k : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hfl
              _ ≤ t := Nat.floor_le htnn
          have h2 : ((k - 1 : ℕ) : ℝ) + 1 = k := by
            have h1k : 1 ≤ k := hk
            push_cast [Nat.cast_sub h1k]
            ring
          rw [hii, h2]
          linarith
      refine Set.mem_iUnion.2 ⟨⟨i, hik⟩, ?_⟩
      rw [mem_deltaPiece_iff hn hk hik y]
      refine ⟨hy.1, ?_, ?_⟩
      · rw [← hs]
        have hle : (i : ℝ) * s ≤ t * s := by nlinarith
        rw [ht] at hle
        field_simp at hle ⊢
        linarith
      · rw [← hs]
        have hle : t * s ≤ ((i : ℝ) + 1) * s := by nlinarith
        rw [ht] at hle
        field_simp at hle ⊢
        linarith

/-- The linear functional `y ↦ c₀ * y₀ + c₁ * ∑ y`. -/
def coordSumFunctional (hn : 0 < n) (c₀ c₁ : ℝ) : Pt n →ₗ[ℝ] ℝ where
  toFun := fun y => c₀ * y ⟨0, hn⟩ + c₁ * ∑ a, y a
  map_add' := by intro y z; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' := by
    intro r y
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
    ring

theorem interior_deltaPiece_disjoint_aux {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {i j : ℕ}
    (hij : i < j) (hj : j < k) :
    interior (deltaPiece n k i) ∩ interior (deltaPiece n k j) = ∅ := by
  have hi : i < k := lt_trans hij hj
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← interior_inter]
  refine interior_eq_empty_of_linear_eq (coordSumFunctional hn ((k : ℝ) - (i + 1)) ((i : ℝ) + 1))
    ((i : ℝ) + 1) (Pi.single ⟨0, hn⟩ 1) ?_ ?_
  · have hval : (coordSumFunctional hn ((k : ℝ) - (i + 1)) ((i : ℝ) + 1)) (Pi.single ⟨0, hn⟩ 1)
        = (k : ℝ) := by
      simp [coordSumFunctional]
    rw [hval]
    exact hkpos.ne'
  · rintro y ⟨hyi, hyj⟩
    obtain ⟨-, hlowi, hhighi⟩ := (mem_deltaPiece_iff hn hk hi y).1 hyi
    obtain ⟨-, hlowj, -⟩ := (mem_deltaPiece_iff hn hk hj y).1 hyj
    have hs := sVal_nonneg hn hk hi hyi
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have heq : (k : ℝ) * y ⟨0, hn⟩ = ((i : ℝ) + 1) * (1 - ∑ a, y a + y ⟨0, hn⟩) := by
      nlinarith
    show ((k : ℝ) - ((i : ℝ) + 1)) * y ⟨0, hn⟩ + ((i : ℝ) + 1) * ∑ a, y a = (i : ℝ) + 1
    nlinarith [heq]

/-- Two distinct pieces of the standard simplex have disjoint interiors. -/
theorem interior_deltaPiece_disjoint {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (i j : Fin k)
    (hij : i ≠ j) : interior (deltaPiece n k i) ∩ interior (deltaPiece n k j) = ∅ := by
  have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact interior_deltaPiece_disjoint_aux hn hk h j.isLt
  · rw [Set.inter_comm]
    exact interior_deltaPiece_disjoint_aux hn hk h i.isLt

/-- **Refinement.** An equidissection of `R` into `m` simplices can be refined to an
equidissection into `m * k` simplices. -/
theorem SimplexDissection.exists_of_mul {n : ℕ} {R : Set (Pt n)} (hn : 0 < n)
    (D : SimplexDissection n R) (hD : D.IsEqui) {k : ℕ} (hk : 0 < k) :
    ∃ D' : SimplexDissection n R, D'.m = D.m * k ∧ D'.IsEqui := by
  classical
  have hMdet : ∀ c : Fin D.m, (simplexMatrix (D.cells c)).det ≠ 0 :=
    fun c => det_simplexMatrix_ne_zero _
  have hLdet : ∀ i : Fin k, (splitMatrix n k i).det = ((k : ℝ)⁻¹) := fun _ => det_splitMatrix hn
  have hprod : ∀ (c : Fin D.m) (i : Fin k),
      (simplexMatrix (D.cells c) * splitMatrix n k i).det ≠ 0 := by
    intro c i
    rw [Matrix.det_mul]
    exact mul_ne_zero (hMdet c) (det_splitMatrix_ne_zero hn hk)
  set cell : Fin D.m × Fin k → Simplex ℝ (Pt n) n := fun p =>
    affSimplex (affPt ((D.cells p.1).points 0) (simplexMatrix (D.cells p.1)) (splitVec n k p.2))
      (simplexMatrix (D.cells p.1) * splitMatrix n k p.2) (hprod p.1 p.2) with hcell
  have hsolid : ∀ p : Fin D.m × Fin k, solid (cell p)
      = affPt ((D.cells p.1).points 0) (simplexMatrix (D.cells p.1)) '' deltaPiece n k p.2 := by
    intro p
    rw [hcell]
    simp only
    rw [solid_affSimplex, deltaPiece, ← Set.image_comp]
    apply congrArg (· '' deltaSet n)
    funext x
    exact affPt_comp _ _ _ _ x
  have hcellsolid : ∀ c : Fin D.m, solid (D.cells c)
      = affPt ((D.cells c).points 0) (simplexMatrix (D.cells c)) '' deltaSet n := by
    intro c
    rw [solid_eq_affSimplex (D.cells c), solid_affSimplex]
  have hsub : ∀ p : Fin D.m × Fin k, solid (cell p) ⊆ solid (D.cells p.1) := by
    intro p
    rw [hsolid p, hcellsolid p.1]
    exact Set.image_mono (deltaPiece_subset hn hk p.2.isLt)
  have hvol : ∀ p : Fin D.m × Fin k, volume (solid (cell p))
      = ENNReal.ofReal ((k : ℝ)⁻¹) * volume (solid (D.cells p.1)) := by
    intro p
    rw [hcell]
    simp only
    rw [volume_solid_affSimplex, Matrix.det_mul, hLdet p.2, abs_mul, hcellsolid p.1,
      volume_affPt_image, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((k:ℝ)⁻¹)),
      ENNReal.ofReal_mul (abs_nonneg _)]
    ring
  refine ⟨{ m := D.m * k
            cells := fun q => cell (finProdFinEquiv.symm q)
            union_eq := ?_
            interiors_disjoint := ?_ }, rfl, ?_⟩
  · have hre : (⋃ q, solid (cell (finProdFinEquiv.symm q))) = ⋃ p, solid (cell p) :=
      Set.iUnion_congr_of_surjective finProdFinEquiv.symm finProdFinEquiv.symm.surjective
        fun _ => rfl
    have hcc : (⋃ (c : Fin D.m) (i : Fin k), solid (cell (c, i))) = ⋃ c, solid (D.cells c) := by
      refine Set.iUnion_congr fun c => ?_
      rw [hcellsolid c, ← iUnion_deltaPiece (n := n) hn hk, Set.image_iUnion]
      exact Set.iUnion_congr fun i => hsolid (c, i)
    rw [hre, Set.iUnion_prod', hcc, D.union_eq]
  · intro q q' hqq
    set p := finProdFinEquiv.symm q with hp
    set p' := finProdFinEquiv.symm q' with hp'
    have hpp : p ≠ p' := fun h => hqq (by rw [hp, hp'] at h; exact finProdFinEquiv.symm.injective h)
    by_cases hc : p.1 = p'.1
    · have hi : p.2 ≠ p'.2 := by
        intro h
        exact hpp (Prod.ext hc h)
      rw [hsolid p, hsolid p']
      rw [← hc]
      rw [← image_interior_affPt _ _ (hMdet p.1), ← image_interior_affPt _ _ (hMdet p.1),
        ← Set.image_inter (affPt_injective (hMdet p.1)),
        interior_deltaPiece_disjoint hn hk p.2 p'.2 hi]
      simp
    · have h1 : interior (solid (cell p)) ⊆ interior (solid (D.cells p.1)) :=
        interior_mono (hsub p)
      have h2 : interior (solid (cell p')) ⊆ interior (solid (D.cells p'.1)) :=
        interior_mono (hsub p')
      have := D.interiors_disjoint p.1 p'.1 hc
      exact Set.eq_empty_of_subset_empty (this ▸ Set.inter_subset_inter h1 h2)
  · intro q q'
    simp only
    rw [hvol, hvol, hD (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q').1]
end Monsky
