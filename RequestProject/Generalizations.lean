import RequestProject.Monsky
import RequestProject.SimplexDissection
import RequestProject.RegularPolygon

/-!
# Generalizations of Monsky's theorem (Theorems 4.5 and 4.6)

This file formalises the two generalizations quoted at the end of the paper
*An Exposition of Monsky's Theorem* (W. Sablan):

* Theorem 4.5 (Mead) -- the unit hypercube in `ℝⁿ` can be equidissected into `m`
  simplices if and only if `n !` divides `m`;
* Theorem 4.6 (Kasimatis) -- for `n ≥ 5`, a regular `n`-gon can be decomposed into `m`
  triangles of equal area if and only if `n` divides `m`.

The dissections are the `n`-dimensional dissections `Monsky.SimplexDissection` of
`RequestProject/SimplexDissection.lean`, and "equal area" is "equal volume",
`Monsky.SimplexDissection.IsEqui`; in the plane the Lebesgue measure of a solid triangle
is its area (`Monsky.volume_solid`), so the two-dimensional statement is the one of the
paper.

Each theorem is split into its two directions:

* the constructions, `Monsky.exists_equidissection_unitCube` (Kuhn's triangulation of the
  cube into `n !` simplices, refined) and `Monsky.exists_equidissection_regularNGon` (the
  fan of `n` triangles from the centre of the polygon, refined);
* the divisibility statements, `Monsky.factorial_dvd_of_equidissection_unitCube` and
  `Monsky.dvd_of_equidissection_regularNGon`.

The constructions are proved here (and, for the polygon, in
`RequestProject/RegularPolygon.lean`).  The two divisibility statements -- the deep halves
of the theorems of Mead and of Kasimatis -- are left as `sorry`, and so are the two
equivalences `Monsky.mead` and `Monsky.kasimatis` that they feed.
-/

namespace Monsky

open scoped Classical

open Affine Sperner MeasureTheory Matrix Nat

/-! ## Dissections of the unit hypercube: Theorem 4.5 (Mead) -/

/-- The unit hypercube `[0,1]ⁿ ⊆ ℝⁿ`. -/
def unitCube (n : ℕ) : Set (Pt n) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- The matrix of the `σ`-th simplex of Kuhn's triangulation of the unit cube: its
`j`-th column is the indicator vector of `{σ 0, …, σ j}`. -/
def kuhnMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => if σ.symm a ≤ b then 1 else 0

theorem abs_det_kuhnMatrix (σ : Equiv.Perm (Fin n)) : |(kuhnMatrix σ).det| = 1 := by
  set U : Matrix (Fin n) (Fin n) ℝ := fun a b => if a ≤ b then 1 else 0 with hU
  have hsub : kuhnMatrix σ = U.submatrix σ.symm id := rfl
  have hUdet : U.det = 1 := by
    have htri : U.BlockTriangular id := by
      intro a b hab
      have : ¬ (a ≤ b) := by
        simp only [id] at hab
        omega
      simp [hU, this]
    rw [Matrix.det_of_upperTriangular htri]
    simp [hU]
  rw [hsub, Matrix.det_permute, hUdet, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem det_kuhnMatrix_ne_zero (σ : Equiv.Perm (Fin n)) : (kuhnMatrix σ).det ≠ 0 := by
  intro h
  have := abs_det_kuhnMatrix σ
  rw [h] at this
  simp at this

theorem kuhn_mulVec (σ : Equiv.Perm (Fin n)) (c : Pt n) (j : Fin n) :
    ((kuhnMatrix σ).mulVec c) (σ j) = ∑ b, if j ≤ b then c b else 0 := by
  simp only [Matrix.mulVec, dotProduct, kuhnMatrix, Equiv.symm_apply_apply]
  exact Finset.sum_congr rfl fun b _ => by split <;> simp

/-- The `σ`-th simplex of Kuhn's triangulation of the unit cube: the set of points whose
coordinates are decreasing in the order given by `σ`. -/
def kuhnRegion {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Pt n) :=
  {x | (∀ a b : Fin n, a ≤ b → x (σ b) ≤ x (σ a)) ∧ (∀ a, 0 ≤ x a) ∧ ∀ a, x a ≤ 1}

theorem image_deltaSet_subset_kuhnRegion (σ : Equiv.Perm (Fin n)) :
    affPt 0 (kuhnMatrix σ) '' deltaSet n ⊆ kuhnRegion σ := by
  rintro _ ⟨c, hc, rfl⟩
  have hval : ∀ j : Fin n, affPt 0 (kuhnMatrix σ) c (σ j) = ∑ b, if j ≤ b then c b else 0 := by
    intro j
    simp only [affPt, zero_add]
    exact kuhn_mulVec σ c j
  have hval' : ∀ a : Fin n, affPt 0 (kuhnMatrix σ) c a
      = ∑ b, if σ.symm a ≤ b then c b else 0 := by
    intro a
    have := hval (σ.symm a)
    rwa [Equiv.apply_symm_apply] at this
  refine ⟨fun a b hab => ?_, fun a => ?_, fun a => ?_⟩
  · rw [hval, hval]
    refine Finset.sum_le_sum fun b' _ => ?_
    by_cases h : b ≤ b'
    · rw [if_pos h, if_pos (le_trans hab h)]
    · rw [if_neg h]
      split
      · exact hc.1 b'
      · exact le_refl 0
  · rw [hval']
    refine Finset.sum_nonneg fun b' _ => ?_
    split
    · exact hc.1 b'
    · exact le_refl 0
  · rw [hval']
    refine le_trans (Finset.sum_le_sum fun b' _ => ?_) hc.2
    split
    · exact le_refl _
    · exact hc.1 b'

theorem kuhnRegion_subset_cube (σ : Equiv.Perm (Fin n)) : kuhnRegion σ ⊆ unitCube n := by
  rintro x ⟨-, h0, h1⟩ a
  exact ⟨h0 a, h1 a⟩

theorem sum_telescope (f : ℕ → ℝ) (N j : ℕ) (hj : j ≤ N) :
    ∑ b ∈ Finset.range N, (if j ≤ b then f b - f (b+1) else 0) = f j - f N := by
  have h1 : ∑ b ∈ Finset.range N, (if j ≤ b then f b - f (b+1) else 0)
      = ∑ b ∈ Finset.Ico j N, (f b - f (b+1)) := by
    rw [← Finset.sum_filter]
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [h1, Finset.sum_Ico_eq_sub _ hj, Finset.sum_range_sub' f, Finset.sum_range_sub' f]
  ring

theorem kuhnRegion_subset_image (σ : Equiv.Perm (Fin n)) :
    kuhnRegion σ ⊆ affPt 0 (kuhnMatrix σ) '' deltaSet n := by
  rintro x ⟨hmono, hx0, hx1⟩
  set f : ℕ → ℝ := fun j => if h : j < n then x (σ ⟨j, h⟩) else 0 with hf
  have hfval : ∀ b : Fin n, f b.val = x (σ b) := by
    intro b
    simp only [hf, dif_pos b.isLt]
  have hfn : f n = 0 := by simp [hf]
  set c : Pt n := fun b => f b.val - f (b.val + 1) with hc
  have hcnn : ∀ b : Fin n, 0 ≤ c b := by
    intro b
    simp only [hc]
    rcases lt_or_ge (b.val + 1) n with h | h
    · have : f (b.val + 1) = x (σ ⟨b.val + 1, h⟩) := by simp only [hf, dif_pos h]
      rw [this, hfval b]
      have hble : b ≤ (⟨b.val + 1, h⟩ : Fin n) := by simp [Fin.le_def]
      linarith [hmono b ⟨b.val + 1, h⟩ hble]
    · have : f (b.val + 1) = 0 := by
        simp only [hf]
        rw [dif_neg (by omega)]
      rw [this, hfval b]
      linarith [hx0 (σ b)]
  have hkey : ∀ j : Fin n, ∑ b, (if j ≤ b then c b else 0) = x (σ j) := by
    intro j
    have h1 : ∑ b : Fin n, (if j ≤ b then c b else 0)
        = ∑ b ∈ Finset.range n, (if j.val ≤ b then f b - f (b+1) else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if j.val ≤ i then f i - f (i+1) else 0) n]
      exact Finset.sum_congr rfl fun b _ => by
        by_cases h : j ≤ b
        · rw [if_pos h, if_pos (by rwa [Fin.le_def] at h)]
        · rw [if_neg h, if_neg (by rwa [Fin.le_def] at h)]
    rw [h1, sum_telescope f n j.val (le_of_lt j.isLt), hfn, sub_zero, hfval j]
  refine ⟨c, ⟨hcnn, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · have hk := hkey ⟨0, hn⟩
      have hz : ∀ b : Fin n, (⟨0, hn⟩ : Fin n) ≤ b := by
        intro b; simp [Fin.le_def]
      have h2 : ∑ b : Fin n, c b = x (σ ⟨0, hn⟩) := by
        rw [← hk]
        exact Finset.sum_congr rfl fun b _ => (if_pos (hz b)).symm
      rw [h2]
      exact hx1 (σ ⟨0, hn⟩)
  · funext a
    simp only [affPt, zero_add]
    have h3 := kuhn_mulVec σ c (σ.symm a)
    rw [Equiv.apply_symm_apply] at h3
    rw [h3, hkey (σ.symm a), Equiv.apply_symm_apply]

/-- The solid simplex of the `σ`-th Kuhn matrix is the `σ`-th Kuhn region. -/
theorem solid_kuhn (σ : Equiv.Perm (Fin n)) :
    solid (affSimplex 0 (kuhnMatrix σ) (det_kuhnMatrix_ne_zero σ)) = kuhnRegion σ := by
  rw [solid_affSimplex]
  exact Set.Subset.antisymm (image_deltaSet_subset_kuhnRegion σ) (kuhnRegion_subset_image σ)

theorem exists_mem_kuhnRegion {x : Pt n} (hx : x ∈ unitCube n) :
    ∃ σ : Equiv.Perm (Fin n), x ∈ kuhnRegion σ := by
  classical
  refine ⟨Fin.revPerm.trans (Tuple.sort x), ?_, fun a => (hx a).1, fun a => (hx a).2⟩
  intro a b hab
  exact Tuple.monotone_sort x (Fin.rev_le_rev.2 hab)

/-- The `n !` Kuhn regions cover the unit cube. -/
theorem iUnion_kuhnRegion (n : ℕ) : (⋃ σ : Equiv.Perm (Fin n), kuhnRegion σ) = unitCube n := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun σ => kuhnRegion_subset_cube σ
  · intro x hx
    obtain ⟨σ, hσ⟩ := exists_mem_kuhnRegion hx
    exact Set.mem_iUnion.2 ⟨σ, hσ⟩

theorem perm_eq_of_monotone {n : ℕ} (g : Equiv.Perm (Fin n)) (h : Monotone g) :
    ∀ x, g x = x := by
  have hs : StrictMono g := h.strictMono_of_injective g.injective
  have hs' : StrictMono (g.symm : Fin n → Fin n) := by
    intro u v huv
    by_contra hcon
    push_neg at hcon
    have h4 := h hcon
    simp only [Equiv.apply_symm_apply] at h4
    exact absurd huv (not_lt.2 h4)
  intro x
  have h1 : x ≤ g x := hs.le_apply
  have h2 : x ≤ g.symm x := hs'.le_apply
  have h3 : g x ≤ x := by
    have := h h2
    simpa using this
  exact le_antisymm h3 h1

/-- Two distinct Kuhn regions have disjoint interiors. -/
theorem interior_kuhnRegion_disjoint (σ τ : Equiv.Perm (Fin n)) (hστ : σ ≠ τ) :
    interior (kuhnRegion σ) ∩ interior (kuhnRegion τ) = ∅ := by
  set g : Equiv.Perm (Fin n) := τ.trans σ.symm with hg
  have hgne : ¬ Monotone g := by
    intro hm
    apply hστ
    have hid : ∀ x, g x = x := perm_eq_of_monotone g hm
    have hst : ∀ x, σ.symm (τ x) = x := hid
    refine Equiv.ext fun x => ?_
    exact ((Equiv.symm_apply_eq σ).1 (hst x)).symm
  obtain ⟨a, b, hab, hgt⟩ : ∃ a b : Fin n, a ≤ b ∧ g b < g a := by
    simp only [Monotone, not_forall, not_le] at hgne
    obtain ⟨a, b, hab, h⟩ := hgne
    exact ⟨a, b, hab, h⟩
  have hne : τ a ≠ τ b := by
    intro h
    have : a = b := τ.injective h
    rw [this] at hgt
    exact lt_irrefl _ hgt
  rw [← interior_inter]
  refine interior_eq_empty_of_linear_eq
    ((LinearMap.proj (τ a) : Pt n →ₗ[ℝ] ℝ) - LinearMap.proj (τ b)) 0
    (Pi.single (τ a) 1) ?_ ?_
  · simp [Ne.symm hne]
  · rintro y ⟨hyσ, hyτ⟩
    have h1 : y (τ b) ≤ y (τ a) := hyτ.1 a b hab
    have h2 : y (τ a) ≤ y (τ b) := by
      have := hyσ.1 (g b) (g a) (le_of_lt hgt)
      simpa [hg, Equiv.apply_symm_apply] using this
    show y (τ a) - y (τ b) = 0
    linarith

/-- **Kuhn's triangulation.** The unit cube of `ℝⁿ` is equidissected into `n !`
simplices. -/
theorem exists_equidissection_unitCube_factorial (n : ℕ) :
    ∃ D : SimplexDissection n (unitCube n), D.m = n ! ∧ D.IsEqui := by
  classical
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = n ! := by rw [Fintype.card_perm, Fintype.card_fin]
  set e : Equiv.Perm (Fin n) ≃ Fin (n !) := Fintype.equivFinOfCardEq hcard with he
  refine ⟨⟨n !, fun i => affSimplex 0 (kuhnMatrix (e.symm i)) (det_kuhnMatrix_ne_zero _),
    ?_, ?_⟩, rfl, ?_⟩
  · have h1 : ∀ i : Fin (n !),
        solid (affSimplex 0 (kuhnMatrix (e.symm i)) (det_kuhnMatrix_ne_zero (e.symm i)))
          = kuhnRegion (e.symm i) := fun i => solid_kuhn _
    rw [Set.iUnion_congr h1, e.symm.surjective.iUnion_comp (fun σ => kuhnRegion σ),
      iUnion_kuhnRegion]
  · intro i j hij
    rw [solid_kuhn, solid_kuhn]
    exact interior_kuhnRegion_disjoint _ _ (fun h => hij (by simpa using congrArg e h))
  · intro i j
    rw [volume_solid_affSimplex, volume_solid_affSimplex, abs_det_kuhnMatrix,
      abs_det_kuhnMatrix]

/-- The easy direction of Theorem 4.5: if `n !` divides `m` then the unit cube of `ℝⁿ`
can be equidissected into `m` simplices. -/
theorem exists_equidissection_unitCube {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : n ! ∣ m) :
    ∃ D : SimplexDissection n (unitCube n), D.m = m ∧ D.IsEqui := by
  obtain ⟨k, rfl⟩ := h
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hm
    · exact hk
  obtain ⟨D, hDm, hD⟩ := exists_equidissection_unitCube_factorial n
  obtain ⟨D', hD'm, hD'⟩ := SimplexDissection.exists_of_mul hn D hD hk
  exact ⟨D', by rw [hD'm, hDm], hD'⟩

/-- The hard direction of Theorem 4.5: an equidissection of the unit cube of `ℝⁿ` into
`m > 0` simplices forces `n !` to divide `m`.  This is the deep half of Mead's theorem and
is left unproved here. -/
theorem factorial_dvd_of_equidissection_unitCube {n : ℕ} (hn : 0 < n)
    (D : SimplexDissection n (unitCube n)) (hD : D.IsEqui) (hm : 0 < D.m) : n ! ∣ D.m := by
  sorry

/-- **Theorem 4.5 (Mead).** The unit hypercube `C ⊆ ℝⁿ` can be equidissected into `m`
simplices if and only if `m` is a multiple of `n !`. -/
theorem mead (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (∃ D : SimplexDissection n (unitCube n), D.m = m ∧ D.IsEqui) ↔ n ! ∣ m := by
  constructor
  · rintro ⟨D, rfl, hD⟩
    exact factorial_dvd_of_equidissection_unitCube hn D hD hm
  · exact exists_equidissection_unitCube hn hm

/-! ## Dissections of a regular polygon: Theorem 4.6 (Kasimatis)

The definitions `Monsky.ngonVertex` and `Monsky.regularNGon`, the fan triangles
`Monsky.fanSimplex` and the construction direction of Theorem 4.6
(`Monsky.exists_equidissection_regularNGon`) are in
`RequestProject/RegularPolygon.lean`. -/

/-- The `n` triangles of the fan from the centre of the regular `n`-gon cover it. -/
theorem iUnion_ngonFan {n : ℕ} (hn : 3 ≤ n) :
    (⋃ k : Fin n, convexHull ℝ {0, ngonVertex n k, ngonVertex n (k + 1)}) = regularNGon n := by
  rw [← iUnion_solid_fanSimplex hn]
  exact Set.iUnion_congr fun k => (solid_fanSimplex hn (k : ℕ)).symm

/-- The hard direction of Theorem 4.6: for `n ≥ 5`, a dissection of the regular `n`-gon
into `m > 0` triangles of equal area forces `n` to divide `m`.  This is the deep half of
Kasimatis' theorem and is left unproved here. -/
theorem dvd_of_equidissection_regularNGon {n : ℕ} (hn : 5 ≤ n)
    (D : SimplexDissection 2 (regularNGon n)) (hD : D.IsEqui) (hm : 0 < D.m) : n ∣ D.m := by
  sorry

/-- **Theorem 4.6 (Kasimatis).** For `n ≥ 5`, a regular `n`-gon can be decomposed into
`m` triangles of equal area if and only if `m` is a multiple of `n`. -/
theorem kasimatis (n m : ℕ) (hn : 5 ≤ n) (hm : 0 < m) :
    (∃ D : SimplexDissection 2 (regularNGon n), D.m = m ∧ D.IsEqui) ↔ n ∣ m := by
  constructor
  · rintro ⟨D, rfl, hD⟩
    exact dvd_of_equidissection_regularNGon hn D hD hm
  · exact exists_equidissection_regularNGon (by omega) hm

end Monsky
