import RequestProject.PadicAbsoluteValue
import RequestProject.Sperner
import RequestProject.TriangleArea

/-!
# Section 4: Proof of Monsky's theorem

This file formalises the statements of Section 4 of the paper
*An Exposition of Monsky's Theorem* (W. Sablan):

* the labelling of the plane by the three sets `P₀, P₁, P₂` defined from a
  non-archimedean extension `|.|'₂` of the `2`-adic absolute value to `ℝ`
  (the sets pictured in Figure 4);
* Proposition 4.1 -- the labelling is invariant under translation by points of `P₀`;
* Lemma 4.2 -- a complete triangle `T` satisfies `|area T|'₂ > 1`;
* the two claims established in the proof of Theorem 4.3 for the unit square:
  complete edges occur only on the boundary segment from `(0,0)` to `(1,0)`, and their
  number is odd;
* Theorem 4.3 -- Monsky's theorem.

Throughout, `v` denotes a non-archimedean absolute value on `ℝ` extending the `2`-adic
absolute value of `ℚ`; such a `v` exists by `Monsky.exists_extension_of_padicAbs`.

## Relation to `RequestProject.Sperner`

The geometric vocabulary is the simplex-based one of `RequestProject.Sperner`: the
plane is `Sperner.Pt 2 = (Fin 2 → ℝ)`, a triangle is a `2`-simplex
`Affine.Simplex ℝ (Sperner.Pt 2) 2`, the solid triangle it spans is `Sperner.solid`,
and its edges are the facets `Sperner.facetSet`.  The square dissected in Monsky's
theorem is not a simplex, so the triangulations used here are the triangulations of an
arbitrary plane region provided by `Sperner.Triangulation`, and the dictionary with
Sections 3 and 4 of the paper is:

* Definitions 3.1 and 3.2 (a dissection of a plane region into triangles meeting
  edge-to-edge) -- `Sperner.Triangulation R` for `R ⊆ ℝ²`; the nondegeneracy of the
  triangles is automatic, since a `2`-simplex has affinely independent vertices;
* a *complete triangle* -- a triangle whose three vertices carry the three labels --
  is a *good* elementary simplex, `Sperner.Triangulation.IsGood`;
* a *complete edge* -- an edge whose two endpoints are labelled `P₀` and `P₁` -- is a
  *door*, `Sperner.IsDoor` (for `n = 2`, the two labels other than `Fin.last 2 = 2`),
  and the complete edges on the boundary are
  `Sperner.Triangulation.boundaryDoors`;
* Lemma 3.3 (Sperner's lemma for a plane region) is
  `Sperner.card_goodCells_parity_general`, with the corollary
  `Sperner.exists_good_of_odd_boundaryDoors`.

All statements of Section 4 are proved here.  The only unproved inputs are the two
assumed statements in `RequestProject/Sperner.lean`, namely Sperner's lemma
`Sperner.exists_good_of_odd_boundaryDoors` and the boundary-subdivision statement
`Sperner.exists_boundary_chain`.
-/

namespace Monsky

open scoped Classical

open Affine Sperner

/-- **Definition 3.1.** A triangulation of a plane region is an *equidissection* when
all of its triangles have the same area. -/
def IsEqui {R : Set Pt2} (t : Triangulation R) : Prop :=
  ∀ i j, area (t.cells i) = area (t.cells j)

section Labelling

variable (v : FieldAbsoluteValue ℝ)

/-- The set `P₀ = {(x, y) : |x|'₂ < 1, |y|'₂ < 1}`. -/
def P0 : Set Pt2 := {q | v (q 0) < 1 ∧ v (q 1) < 1}

/-- The set `P₁ = {(x, y) : |x|'₂ ≥ 1, |x|'₂ ≥ |y|'₂}`. -/
def P1 : Set Pt2 := {q | 1 ≤ v (q 0) ∧ v (q 1) ≤ v (q 0)}

/-- The set `P₂ = {(x, y) : |y|'₂ ≥ 1, |y|'₂ > |x|'₂}`. -/
def P2 : Set Pt2 := {q | 1 ≤ v (q 1) ∧ v (q 0) < v (q 1)}

/-- The labelling of the plane by `P₀`, `P₁`, `P₂` used in the proof of Monsky's
theorem. -/
noncomputable def label (q : Pt2) : Fin 3 :=
  if v (q 0) < 1 ∧ v (q 1) < 1 then 0 else if v (q 1) ≤ v (q 0) then 1 else 2

/-- The sets `P₀`, `P₁`, `P₂` partition the plane (Figure 4). -/
theorem P_partition :
    P0 v ∪ P1 v ∪ P2 v = Set.univ ∧ Disjoint (P0 v) (P1 v) ∧ Disjoint (P0 v) (P2 v) ∧
      Disjoint (P1 v) (P2 v) := by
  refine ⟨Set.eq_univ_of_forall fun q => ?_, ?_, ?_, ?_⟩
  · by_cases h : v (q 0) < 1 ∧ v (q 1) < 1
    · exact Or.inl (Or.inl h)
    · rcases le_or_gt (v (q 1)) (v (q 0)) with h1 | h1
      · refine Or.inl (Or.inr ⟨?_, h1⟩)
        by_contra hx
        exact h ⟨lt_of_not_ge hx, lt_of_le_of_lt h1 (lt_of_not_ge hx)⟩
      · refine Or.inr ⟨?_, h1⟩
        by_contra hy
        exact h ⟨lt_trans h1 (lt_of_not_ge hy), lt_of_not_ge hy⟩
  · rw [Set.disjoint_left]
    rintro q ⟨h0, -⟩ ⟨h1, -⟩
    exact absurd h0 (not_lt.2 h1)
  · rw [Set.disjoint_left]
    rintro q ⟨-, h0⟩ ⟨h1, -⟩
    exact absurd h0 (not_lt.2 h1)
  · rw [Set.disjoint_left]
    rintro q ⟨-, h1⟩ ⟨-, h2⟩
    exact absurd h1 (not_le.2 h2)

/-- `label` computes membership in `P₀`. -/
theorem label_eq_zero_iff (q : Pt2) : label v q = 0 ↔ q ∈ P0 v := by
  unfold label P0
  split_ifs with h h' <;> simp_all [Set.mem_setOf_eq]

/-- `label` computes membership in `P₁`. -/
theorem label_eq_one_iff (q : Pt2) : label v q = 1 ↔ q ∈ P1 v := by
  unfold label P1
  simp only [Set.mem_setOf_eq]
  split_ifs with h h'
  · refine ⟨fun hc => absurd hc (by decide), fun hc => absurd h.1 (not_lt.2 hc.1)⟩
  · refine ⟨fun _ => ⟨?_, h'⟩, fun _ => rfl⟩
    by_contra hx
    exact h ⟨lt_of_not_ge hx, lt_of_le_of_lt h' (lt_of_not_ge hx)⟩
  · exact ⟨fun hc => absurd hc (by decide), fun hc => absurd hc.2 h'⟩

/-- `label` computes membership in `P₂`. -/
theorem label_eq_two_iff (q : Pt2) : label v q = 2 ↔ q ∈ P2 v := by
  unfold label P2
  simp only [Set.mem_setOf_eq]
  split_ifs with h h'
  · refine ⟨fun hc => absurd hc (by decide), fun hc => absurd h.2 (not_lt.2 hc.1)⟩
  · exact ⟨fun hc => absurd hc (by decide), fun hc => absurd hc.2 (not_lt.2 h')⟩
  · refine ⟨fun _ => ⟨?_, lt_of_not_ge h'⟩, fun _ => rfl⟩
    by_contra hy
    exact h ⟨lt_trans (lt_of_not_ge h') (lt_of_not_ge hy), lt_of_not_ge hy⟩

/-- **Proposition 4.1.** A point of `P₁` translated by a point of `P₀` still lies
in `P₁`. -/
theorem P1_add_P0 (hv : IsNonarchimedean v) {q₀ q₁ : Pt2} (h₀ : q₀ ∈ P0 v)
    (h₁ : q₁ ∈ P1 v) : q₁ + q₀ ∈ P1 v := by
  obtain ⟨h00, h01⟩ := h₀
  obtain ⟨h10, h11⟩ := h₁
  have e0 : v ((q₁ + q₀) 0) = v (q₁ 0) := by
    simpa using absoluteValue_add_eq_of_lt v hv (x := q₁ 0) (y := q₀ 0)
      (lt_of_lt_of_le h00 h10)
  have e1 : v ((q₁ + q₀) 1) ≤ v (q₁ 0) := by
    have := hv (q₁ 1) (q₀ 1)
    have h : max (v (q₁ 1)) (v (q₀ 1)) ≤ v (q₁ 0) :=
      max_le h11 (le_of_lt (lt_of_lt_of_le h01 h10))
    simpa using le_trans (by simpa using this) h
  exact ⟨by rw [e0]; exact h10, by rw [e0]; exact e1⟩

/-- **Proposition 4.1.** A point of `P₂` translated by a point of `P₀` still lies
in `P₂`. -/
theorem P2_add_P0 (hv : IsNonarchimedean v) {q₀ q₂ : Pt2} (h₀ : q₀ ∈ P0 v)
    (h₂ : q₂ ∈ P2 v) : q₂ + q₀ ∈ P2 v := by
  obtain ⟨h00, h01⟩ := h₀
  obtain ⟨h21, h20⟩ := h₂
  have e1 : v ((q₂ + q₀) 1) = v (q₂ 1) := by
    simpa using absoluteValue_add_eq_of_lt v hv (x := q₂ 1) (y := q₀ 1)
      (lt_of_lt_of_le h01 h21)
  have e0 : v ((q₂ + q₀) 0) < v (q₂ 1) := by
    have h : max (v (q₂ 0)) (v (q₀ 0)) < v (q₂ 1) :=
      max_lt h20 (lt_of_lt_of_le h00 h21)
    exact lt_of_le_of_lt (by simpa using hv (q₂ 0) (q₀ 0)) h
  exact ⟨by rw [e1]; exact h21, by rw [e1]; exact e0⟩

/-- The key computation behind Lemma 4.2: the determinant of a triangle whose three
vertices lie in `P₀`, `P₁`, `P₂` respectively has large `2`-adic absolute value. -/
theorem one_lt_v_det2 (hv : IsNonarchimedean v) (h2 : v 2 = 1 / 2) {a b c : Pt2}
    (ha : a ∈ P0 v) (hb : b ∈ P1 v) (hc : c ∈ P2 v) :
    1 < v (|det2 a b c| / 2) := by
  have hna : (-a) ∈ P0 v := by
    obtain ⟨h1, h2'⟩ := ha
    exact ⟨by simpa using h1, by simpa using h2'⟩
  have hB := P1_add_P0 v hv hna hb
  have hC := P2_add_P0 v hv hna hc
  obtain ⟨k1, k2⟩ := hB
  obtain ⟨k3, k4⟩ := hC
  simp only [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg] at k1 k2 k3 k4
  have hpos : (0 : ℝ) < v (b 0 - a 0) := lt_of_lt_of_le zero_lt_one k1
  have hX : 1 ≤ v ((b 0 - a 0) * (c 1 - a 1)) := by
    rw [map_mul]
    exact one_le_mul_of_one_le_of_one_le k1 k3
  have hY : v ((c 0 - a 0) * (b 1 - a 1)) < v ((b 0 - a 0) * (c 1 - a 1)) := by
    rw [map_mul, map_mul]
    have hb1 : 0 ≤ v (b 1 - a 1) := v.nonneg _
    have hc0 : 0 ≤ v (c 0 - a 0) := v.nonneg _
    nlinarith [v.nonneg (c 1 - a 1)]
  have hdet : v (det2 a b c) = v ((b 0 - a 0) * (c 1 - a 1)) := by
    have : det2 a b c = (b 0 - a 0) * (c 1 - a 1) + (-((c 0 - a 0) * (b 1 - a 1))) := by
      simp only [det2]; ring
    rw [this]
    exact absoluteValue_add_eq_of_lt v hv (by simpa using hY)
  have habs : v |det2 a b c| = v (det2 a b c) := by
    rcases abs_cases (det2 a b c) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · rw [h]; simp
  have hne : v (2 : ℝ) ≠ 0 := by rw [h2]; norm_num
  rw [map_div₀, habs, hdet, h2]
  have : (1 : ℝ) ≤ v ((b 0 - a 0) * (c 1 - a 1)) := hX
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 1 / 2)]
  linarith

/-- **Lemma 4.2.** A triangle which is complete for the labelling `label v` -- i.e.
whose three vertices carry the three labels, so that it is *good* in the sense of
`Sperner.Triangulation.IsGood` -- has area of `2`-adic absolute value greater
than `1`. -/
theorem one_lt_abs_area_of_isComplete (hv : IsNonarchimedean v)
    (hq : ∀ q : ℚ, v (q : ℝ) = padicAbs 2 q) (T : PlaneTriangle)
    (hT : Function.Bijective fun j => label v (T.points j)) :
    1 < v (area T) := by
  have h2 : v 2 = 1 / 2 := by
    have := hq 2
    rw [padicAbs_two_two] at this
    simpa using this
  obtain ⟨i0, hi0⟩ := hT.surjective 0
  obtain ⟨i1, hi1⟩ := hT.surjective 1
  obtain ⟨i2, hi2⟩ := hT.surjective 2
  simp only at hi0 hi1 hi2
  have h01 : i0 ≠ i1 := by rintro rfl; rw [hi0] at hi1; exact absurd hi1 (by decide)
  have h02 : i0 ≠ i2 := by rintro rfl; rw [hi0] at hi2; exact absurd hi2 (by decide)
  have h12 : i1 ≠ i2 := by rintro rfl; rw [hi1] at hi2; exact absurd hi2 (by decide)
  have hcase : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have harea : area T = |det2 (T.points i0) (T.points i1) (T.points i2)| / 2 := by
    rw [area_eq_det2]
    congr 1
    rcases hcase i0 with rfl | rfl | rfl <;> rcases hcase i1 with rfl | rfl | rfl <;>
      rcases hcase i2 with rfl | rfl | rfl <;>
        first
          | exact absurd rfl h01
          | exact absurd rfl h02
          | exact absurd rfl h12
          | (rw [abs_eq_abs]; simp only [det2];
              all_goals (first | (left; ring1) | (right; ring1) | (left; trivial)))
  rw [harea]
  exact one_lt_v_det2 v hv h2 ((label_eq_zero_iff v _).1 hi0) ((label_eq_one_iff v _).1 hi1)
    ((label_eq_two_iff v _).1 hi2)

end Labelling

/-!
## Squares in the plane
-/

/-- Rotation of a vector of the plane by a right angle. -/
def rot90 (u : Pt2) : Pt2 := pt (-(u 1)) (u 0)

/-- A square in the plane: the convex hull of `c`, `c + u`, `c + u + u⊥`, `c + u⊥` for a
nonzero vector `u`. -/
def IsSquareRegion (S : Set Pt2) : Prop :=
  ∃ c u : Pt2, u ≠ 0 ∧ S = convexHull ℝ ({c, c + u, c + u + rot90 u, c + rot90 u} : Set Pt2)

/-- The unit square with a corner at the origin. -/
def unitSquare : Set Pt2 :=
  convexHull ℝ ({pt 0 0, pt 1 0, pt 1 1, pt 0 1} : Set Pt2)

/-- The unit square is a square. -/
theorem isSquareRegion_unitSquare : IsSquareRegion unitSquare := by
  refine ⟨pt 0 0, pt 1 0, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [pt] at this
  · unfold unitSquare
    congr 1
    have e1 : pt 0 0 + pt 1 0 = pt 1 0 := by ext i; fin_cases i <;> simp [pt]
    have e2 : pt 0 0 + pt 1 0 + rot90 (pt 1 0) = pt 1 1 := by
      ext i; fin_cases i <;> simp [pt, rot90]
    have e3 : pt 0 0 + rot90 (pt 1 0) = pt 0 1 := by
      ext i; fin_cases i <;> simp [pt, rot90]
    rw [e2, e3, e1]

/-!
### The unit square as a box

The unit square is the box `[0,1] × [0,1]`; this gives its interior and its frontier.
-/

/-- The unit square is the box `[0, 1] × [0, 1]`. -/
theorem unitSquare_eq_pi :
    unitSquare = Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · rintro q (rfl | rfl | rfl | rfl) <;>
        simp [Fin.forall_fin_two, pt, Set.mem_Icc, Pi.le_def]
    · exact convex_pi fun _ _ => convex_Icc _ _
  · intro q hq
    simp only [Set.mem_univ_pi, Set.mem_Icc] at hq
    obtain ⟨h00, h01⟩ := hq 0
    obtain ⟨h10, h11⟩ := hq 1
    have hconv : Convex ℝ unitSquare := convex_convexHull _ _
    have hbot : pt (q 0) 0 ∈ unitSquare := by
      have h := hconv (x := pt 0 0) (subset_convexHull _ _ (by simp))
        (y := pt 1 0) (subset_convexHull _ _ (by simp))
        (a := 1 - q 0) (b := q 0) (by linarith) h00 (by ring)
      have e : (1 - q 0) • pt 0 0 + q 0 • pt 1 0 = pt (q 0) 0 := by
        ext i; fin_cases i <;> simp [pt]
      rwa [e] at h
    have htop : pt (q 0) 1 ∈ unitSquare := by
      have h := hconv (x := pt 0 1) (subset_convexHull _ _ (by simp))
        (y := pt 1 1) (subset_convexHull _ _ (by simp))
        (a := 1 - q 0) (b := q 0) (by linarith) h00 (by ring)
      have e : (1 - q 0) • pt 0 1 + q 0 • pt 1 1 = pt (q 0) 1 := by
        ext i; fin_cases i <;> simp [pt]
      rwa [e] at h
    have h := hconv hbot htop (a := 1 - q 1) (b := q 1) (by linarith) h10 (by ring)
    have e : (1 - q 1) • pt (q 0) 0 + q 1 • pt (q 0) 1 = q := by
      ext i; fin_cases i <;> (simp [pt]; try ring)
    rwa [e] at h

/-- The unit square is closed. -/
theorem isClosed_unitSquare : IsClosed unitSquare := by
  rw [unitSquare_eq_pi]
  exact isClosed_set_pi fun _ _ => isClosed_Icc

/-- The interior of the unit square is the open box. -/
theorem interior_unitSquare :
    interior unitSquare = Set.univ.pi fun _ : Fin 2 => Set.Ioo (0 : ℝ) 1 := by
  rw [unitSquare_eq_pi, interior_pi_set Set.finite_univ]
  simp [interior_Icc]

/-- Membership in the unit square. -/
theorem mem_unitSquare_iff {q : Pt2} :
    q ∈ unitSquare ↔ (0 ≤ q 0 ∧ q 0 ≤ 1) ∧ (0 ≤ q 1 ∧ q 1 ≤ 1) := by
  rw [unitSquare_eq_pi]
  simp only [Fin.forall_fin_two, Set.mem_Icc, Set.mem_pi, Set.mem_univ, forall_const]

/-- Membership in the frontier of the unit square: a point of the box one of whose
coordinates is `0` or `1`. -/
theorem mem_frontier_unitSquare_iff {q : Pt2} :
    q ∈ frontier unitSquare ↔
      ((0 ≤ q 0 ∧ q 0 ≤ 1) ∧ (0 ≤ q 1 ∧ q 1 ≤ 1)) ∧
        (q 0 = 0 ∨ q 0 = 1 ∨ q 1 = 0 ∨ q 1 = 1) := by
  rw [isClosed_unitSquare.frontier_eq, Set.mem_diff, interior_unitSquare,
    mem_unitSquare_iff]
  simp only [Set.mem_univ_pi, Fin.forall_fin_two, Set.mem_Ioo, not_and_or, not_lt]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, hc, hd⟩, h⟩
    refine ⟨⟨⟨ha, hb⟩, hc, hd⟩, ?_⟩
    rcases h with (h | h) | (h | h)
    · exact Or.inl (le_antisymm h ha)
    · exact Or.inr (Or.inl (le_antisymm hb h))
    · exact Or.inr (Or.inr (Or.inl (le_antisymm h hc)))
    · exact Or.inr (Or.inr (Or.inr (le_antisymm hd h)))
  · rintro ⟨⟨⟨ha, hb⟩, hc, hd⟩, h⟩
    refine ⟨⟨⟨ha, hb⟩, hc, hd⟩, ?_⟩
    rcases h with h | h | h | h
    · exact Or.inl (Or.inl (le_of_eq h))
    · exact Or.inl (Or.inr (le_of_eq h.symm))
    · exact Or.inr (Or.inl (le_of_eq h))
    · exact Or.inr (Or.inr (le_of_eq h.symm))

/-!
### Edges of a plane triangle, and doors
-/

/-- A facet of a plane triangle is the segment joining the two vertices other than the
opposite one. -/
theorem facetSet_eq_segment (c : PlaneTriangle) {j i₁ i₂ : Fin 3} (h1 : i₁ ≠ j)
    (h2 : i₂ ≠ j) (h12 : i₁ ≠ i₂) :
    facetSet c j = segment ℝ (c.points i₁) (c.points i₂) := by
  have hcard : ({i₁, i₂} : Finset (Fin 3)).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using h12), Finset.card_singleton]
  have hsub : ({i₁, i₂} : Finset (Fin 3)) ⊆ ({j}ᶜ : Finset (Fin 3)) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_compl, Finset.mem_singleton]
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have hset : ({i₁, i₂} : Finset (Fin 3)) = ({j}ᶜ : Finset (Fin 3)) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hcard, Finset.card_compl, Finset.card_singleton]
    simp
  unfold facetSet faceSet
  rw [← hset]
  rw [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, convexHull_pair]

/-- The two vertices of a door carry the labels `0` and `1`. -/
theorem exists_labels_of_isDoor {L : Pt2 → Fin 3} {c : PlaneTriangle} {j : Fin 3}
    (h : IsDoor L c j) :
    ∃ i₁ i₂ : Fin 3, i₁ ≠ j ∧ i₂ ≠ j ∧ i₁ ≠ i₂ ∧ L (c.points i₁) = 0 ∧
      L (c.points i₂) = 1 := by
  have h0 : (0 : Fin 3) ∈ (fun i => L (c.points i)) '' ({j}ᶜ : Set (Fin 3)) := by
    rw [h]; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; decide
  have h1 : (1 : Fin 3) ∈ (fun i => L (c.points i)) '' ({j}ᶜ : Set (Fin 3)) := by
    rw [h]; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; decide
  obtain ⟨i₁, hi₁, hL₁⟩ := h0
  obtain ⟨i₂, hi₂, hL₂⟩ := h1
  refine ⟨i₁, i₂, hi₁, hi₂, ?_, hL₁, hL₂⟩
  rintro rfl
  rw [hL₁] at hL₂
  exact absurd hL₂ (by decide)

/-- An affine function of `t` taking only the values `0` and `1` on the open interval
`(0, 1)` is constant, with value `0` or `1`. -/
theorem affine_mem_pair_const {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → t < 1 → a + t * b = 0 ∨ a + t * b = 1) :
    b = 0 ∧ (a = 0 ∨ a = 1) := by
  have h1 := h (1 / 4) (by norm_num) (by norm_num)
  have h2 := h (1 / 2) (by norm_num) (by norm_num)
  have h3 := h (3 / 4) (by norm_num) (by norm_num)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    refine ⟨by linarith, ?_⟩ <;> first | (left; linarith) | (right; linarith)

section UnitSquare

variable (v : FieldAbsoluteValue ℝ)

/-- The labels of the four corners of the unit square (Figure 5): `(0,0)` is labelled
`P₀`, `(1,0)` and `(1,1)` are labelled `P₁`, and `(0,1)` is labelled `P₂`.

(The hypothesis that `v` extends the `2`-adic absolute value, which the paper assumes
throughout, turns out not to be needed here: only `v 0 = 0` and `v 1 = 1` are used, and
these hold for every absolute value.) -/
theorem label_unitSquare_corners :
    label v (pt 0 0) = 0 ∧ label v (pt 1 0) = 1 ∧ label v (pt 1 1) = 1 ∧
      label v (pt 0 1) = 2 := by
  have h0 : v 0 = 0 := v.map_zero
  have h1 : v 1 = 1 := v.map_one
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [label, pt, h0, h1]

/-- The bottom edge of the unit square, from `(0,0)` to `(1,0)`. -/
def bottomEdge : Set Pt2 := segment ℝ (pt 0 0) (pt 1 0)

/-- A point of the bottom edge belongs to the bottom edge as soon as its second
coordinate vanishes and its first coordinate lies in `[0, 1]`. -/
theorem mem_bottomEdge {q : Pt2} (h1 : q 1 = 0) (h2 : 0 ≤ q 0) (h3 : q 0 ≤ 1) :
    q ∈ bottomEdge := by
  refine ⟨1 - q 0, q 0, by linarith, h2, by ring, ?_⟩
  ext i
  fin_cases i <;> simp [pt, h1]

/-- A segment of the boundary of the unit square whose endpoints are labelled `0` and
`1` lies on the bottom edge. -/
theorem segment_subset_bottomEdge {a b : Pt2}
    (hseg : segment ℝ a b ⊆ frontier unitSquare) (ha : label v a = 0)
    (hb : label v b = 1) : segment ℝ a b ⊆ bottomEdge := by
  have hv1 : v 1 = 1 := v.map_one
  have hv0 : v 0 = 0 := v.map_zero
  obtain ⟨ha0, ha1⟩ := (label_eq_zero_iff v a).1 ha
  obtain ⟨hb0, -⟩ := (label_eq_one_iff v b).1 hb
  have hafr := hseg (left_mem_segment ℝ a b)
  have hbfr := hseg (right_mem_segment ℝ a b)
  rw [mem_frontier_unitSquare_iff] at hafr hbfr
  obtain ⟨⟨⟨ha00, ha01⟩, ha10, ha11⟩, hacase⟩ := hafr
  obtain ⟨⟨⟨hb00, hb01⟩, hb10, hb11⟩, hbcase⟩ := hbfr
  have hane1 : a 0 ≠ 1 := fun h => by rw [h, hv1] at ha0; exact lt_irrefl 1 ha0
  have ha1ne1 : a 1 ≠ 1 := fun h => by rw [h, hv1] at ha1; exact lt_irrefl 1 ha1
  have hbne0 : b 0 ≠ 0 := fun h => by rw [h, hv0] at hb0; linarith
  have hb0pos : 0 < b 0 := lt_of_le_of_ne hb00 (Ne.symm hbne0)
  have hmem : ∀ t : ℝ, 0 < t → t < 1 → ((1 - t) • a + t • b) ∈ frontier unitSquare := by
    intro t ht0 ht1
    exact hseg ⟨1 - t, t, by linarith, le_of_lt ht0, by ring, rfl⟩
  have hcoord : ∀ t : ℝ, ∀ i : Fin 2,
      ((1 - t) • a + t • b) i = (1 - t) * a i + t * b i := by
    intro t i; simp
  -- the first endpoint lies on the bottom edge
  have haA : a 1 = 0 := by
    by_contra hA
    have ha1pos : 0 < a 1 := lt_of_le_of_ne ha10 (Ne.symm hA)
    have ha1lt : a 1 < 1 := lt_of_le_of_ne ha11 ha1ne1
    have ha0z : a 0 = 0 := by
      rcases hacase with h | h | h | h
      · exact h
      · exact absurd h hane1
      · exact absurd h hA
      · exact absurd h ha1ne1
    have key : ∀ t : ℝ, 0 < t → t < 1 → a 1 + t * (b 1 - a 1) = 0 ∨
        a 1 + t * (b 1 - a 1) = 1 := by
      intro t ht0 ht1
      have h := hmem t ht0 ht1
      rw [mem_frontier_unitSquare_iff] at h
      obtain ⟨-, hcase⟩ := h
      rw [hcoord t 0, hcoord t 1, ha0z] at hcase
      have hx0 : 0 < (1 - t) * 0 + t * b 0 := by nlinarith
      have hx1 : (1 - t) * 0 + t * b 0 < 1 := by nlinarith
      rcases hcase with h | h | h | h
      · exact absurd h (ne_of_gt hx0)
      · exact absurd h (ne_of_lt hx1)
      · left; linarith [h]
      · right; linarith [h]
    obtain ⟨-, hcon⟩ := affine_mem_pair_const key
    rcases hcon with h | h
    · exact hA h
    · exact ha1ne1 h
  -- the second endpoint lies on the bottom edge
  have hbB : b 1 = 0 := by
    by_contra hB
    have hb1pos : 0 < b 1 := lt_of_le_of_ne hb10 (Ne.symm hB)
    have key : ∀ t : ℝ, 0 < t → t < 1 → a 0 + t * (b 0 - a 0) = 0 ∨
        a 0 + t * (b 0 - a 0) = 1 := by
      intro t ht0 ht1
      have h := hmem t ht0 ht1
      rw [mem_frontier_unitSquare_iff] at h
      obtain ⟨-, hcase⟩ := h
      rw [hcoord t 0, hcoord t 1, haA] at hcase
      have hy0 : 0 < (1 - t) * 0 + t * b 1 := by nlinarith
      have hy1 : (1 - t) * 0 + t * b 1 < 1 := by nlinarith
      rcases hcase with h | h | h | h
      · left; linarith [h]
      · right; linarith [h]
      · exact absurd h (ne_of_gt hy0)
      · exact absurd h (ne_of_lt hy1)
    obtain ⟨hcon0, hcon⟩ := affine_mem_pair_const key
    have ha0z : a 0 = 0 := by
      rcases hcon with h | h
      · exact h
      · exact absurd h hane1
    exact hbne0 (by linarith [hcon0, ha0z])
  have hconv : Convex ℝ bottomEdge := convex_segment _ _
  exact hconv.segment_subset (mem_bottomEdge haA ha00 ha01) (mem_bottomEdge hbB hb00 hb01)

/-- First claim in the proof of Theorem 4.3: for the labelling `label v`, a complete edge
on the boundary of the unit square lies on the segment joining `(0,0)` to `(1,0)`.

(As for the labels of the corners, only `v 0 = 0` and `v 1 = 1` are used, so the
hypothesis that `v` extends the `2`-adic absolute value is not needed.) -/
theorem completeEdge_subset_bottomEdge (t : Triangulation unitSquare) {p : Fin t.m × Fin 3}
    (hp : p ∈ t.boundaryDoors (label v)) :
    facetSet (t.cells p.1) p.2 ⊆ bottomEdge := by
  rw [Sperner.Triangulation.boundaryDoors, Finset.mem_filter] at hp
  obtain ⟨-, hdoor, hfr⟩ := hp
  obtain ⟨i₁, i₂, h1, h2, h12, hL1, hL2⟩ := exists_labels_of_isDoor hdoor
  rw [facetSet_eq_segment _ h1 h2 h12] at hfr ⊢
  exact segment_subset_bottomEdge v hfr hL1 hL2

/-- The second coordinate vanishes on the bottom edge. -/
theorem bottomEdge_snd_eq_zero {q : Pt2} (hq : q ∈ bottomEdge) : q 1 = 0 := by
  obtain ⟨s, r, -, -, -, rfl⟩ := hq
  simp [pt]

/-- The bottom edge lies on the boundary of the unit square. -/
theorem bottomEdge_subset_frontier : bottomEdge ⊆ frontier unitSquare := by
  intro q hq
  have hq1 : q 1 = 0 := bottomEdge_snd_eq_zero hq
  obtain ⟨s, r, hs, hr, hsr, rfl⟩ := hq
  rw [mem_frontier_unitSquare_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, Or.inr (Or.inr (Or.inl ?_))⟩ <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pt, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> nlinarith

/-- A point of the bottom edge is never labelled `2`. -/
theorem label_ne_two_of_mem_bottomEdge {q : Pt2} (hq : q ∈ bottomEdge) :
    label v q ≠ 2 := by
  intro h
  obtain ⟨h2, -⟩ := (label_eq_two_iff v q).1 h
  rw [bottomEdge_snd_eq_zero hq, v.map_zero] at h2
  linarith

/-- The parity of the number of colour changes along a finite sequence of colours. -/
theorem card_changes_parity (g : ℕ → Bool) (k : ℕ) :
    (((Finset.range k).filter fun i => g i ≠ g (i + 1)).card) % 2 =
      if g 0 = g k then 0 else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : g k ≠ g (k + 1)
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
      revert ih
      cases hg0 : g 0 <;> cases hgk : g k <;> cases hgk1 : g (k + 1) <;>
        simp_all <;> omega
    · rw [if_neg h]
      revert ih
      cases hg0 : g 0 <;> cases hgk : g k <;> cases hgk1 : g (k + 1) <;> simp_all

/-- Second claim in the proof of Theorem 4.3: the number of complete edges on the
boundary of the unit square is odd.

(Only `v 0 = 0` and `v 1 = 1` are used, so the hypothesis that `v` extends the `2`-adic
absolute value is not needed.) -/
theorem odd_boundaryDoors_unitSquare (t : Triangulation unitSquare) :
    Odd (t.boundaryDoors (label v)).card := by
  obtain ⟨hL0, hL1, -, -⟩ := label_unitSquare_corners v
  obtain ⟨k, c, hc0, hck, hcmem, hcard⟩ :=
    Sperner.exists_boundary_chain t (label v) (a := pt 0 0) (b := pt 1 0)
      bottomEdge_subset_frontier (fun p hp => completeEdge_subset_bottomEdge v t hp)
  set g : ℕ → Bool := fun i => decide (label v (c i) = 1) with hg
  have hfin : ∀ x : Fin 3, x ≠ 2 → x = 0 ∨ x = 1 := by decide
  have hlab : ∀ i ≤ k, label v (c i) = 0 ∨ label v (c i) = 1 := fun i hi =>
    hfin _ (label_ne_two_of_mem_bottomEdge v (hcmem i hi))
  have hfilter : ((Finset.range k).filter fun i => Sperner.IsDoorPair (label v) (c i) (c (i + 1)))
      = ((Finset.range k).filter fun i => g i ≠ g (i + 1)) := by
    refine Finset.filter_congr fun i hi => ?_
    have hik : i < k := Finset.mem_range.1 hi
    have h1 := hlab i (le_of_lt hik)
    have h2 := hlab (i + 1) hik
    simp only [hg, Sperner.IsDoorPair, ne_eq, decide_eq_decide]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> simp
  have hg0 : g 0 = false := by simp [hg, hc0, hL0]
  have hgk : g k = true := by simp [hg, hck, hL1]
  rw [Nat.odd_iff, hcard, hfilter, card_changes_parity g k, if_neg (by rw [hg0, hgk]; simp)]

end UnitSquare

/-- The unit square has area `1`. -/
theorem volume_unitSquare : MeasureTheory.volume unitSquare = 1 := by
  rw [unitSquare_eq_pi]
  simp [Real.volume_Icc_pi]

/-- **Monsky's theorem for the unit square.** -/
theorem monsky_unitSquare (t : Triangulation unitSquare) (ht : IsEqui t) : Even t.m := by
  obtain ⟨v, hv, hq⟩ := exists_extension_of_padicAbs 2
  rcases Nat.eq_zero_or_pos t.m with hm | hm
  · simp [hm]
  obtain ⟨i, hi⟩ := Sperner.exists_good_of_odd_boundaryDoors t (label v)
    (odd_boundaryDoors_unitSquare v t)
  have hsum : MeasureTheory.volume unitSquare
      = ∑ _j : Fin t.m, ENNReal.ofReal (area (t.cells i)) := by
    rw [volume_eq_sum_of_triangulation t]
    exact Finset.sum_congr rfl fun j _ => by rw [volume_solid, ht j i]
  rw [volume_unitSquare, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsum
  have hA : (t.m : ℝ) * area (t.cells i) = 1 := by
    have := hsum.symm
    rwa [ENNReal.ofReal_eq_one] at this
  have hmne : ((t.m : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hareaval : area (t.cells i) = 1 / (t.m : ℝ) := by
    field_simp at hA ⊢
    linarith [hA]
  have hlt := one_lt_abs_area_of_isComplete v hv hq (t.cells i) hi
  rw [hareaval, map_div₀, v.map_one] at hlt
  have hvm : 0 < v (t.m : ℝ) := v.pos (by exact_mod_cast hmne)
  have hvlt : v (t.m : ℝ) < 1 := by
    rw [lt_div_iff₀ hvm] at hlt
    linarith
  have hcast : v (t.m : ℝ) = padicAbs 2 ((t.m : ℚ)) := by
    have := hq (t.m : ℚ)
    rwa [Rat.cast_natCast] at this
  rw [hcast] at hvlt
  have : padicAbs 2 (((t.m : ℤ) : ℚ)) < 1 := by exact_mod_cast hvlt
  have heven : Even ((t.m : ℤ)) := (padicAbs_two_int_lt_one_iff _).1 this
  exact_mod_cast heven

/-!
## Reduction of the general case to the unit square

An invertible affine map of the plane carries a triangulation to a triangulation,
multiplies all areas by the same constant, and takes the unit square to an arbitrary
square; this reduces Theorem 4.3 to `monsky_unitSquare`.
-/

section Transport

/-- The solid triangle of the image of a triangle under an injective affine map. -/
theorem solid_map (f : Pt2 →ᵃ[ℝ] Pt2) (hf : Function.Injective f) (S : PlaneTriangle) :
    solid (S.map f hf) = f '' solid S := by
  unfold solid
  rw [AffineMap.image_convexHull]
  congr 1
  exact Set.range_comp f S.points

/-- The faces of the image of a triangle under an injective affine map. -/
theorem faceSet_map (f : Pt2 →ᵃ[ℝ] Pt2) (hf : Function.Injective f) (S : PlaneTriangle)
    (s : Finset (Fin 3)) : faceSet (S.map f hf) s = f '' faceSet S s := by
  unfold faceSet
  rw [AffineMap.image_convexHull, ← Set.image_comp]
  rfl

/-- **Transport of a triangulation along an invertible affine map of the plane.** -/
noncomputable def mapTriangulation {R R' : Set Pt2} (t : Triangulation R)
    (f g : Pt2 →ᵃ[ℝ] Pt2) (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x)
    (hR : f '' R = R') : Triangulation R' :=
  let hfinj : Function.Injective f := fun x y h => by
    rw [← hgf x, ← hgf y]; exact congrArg g h
  let hom : Pt2 ≃ₜ Pt2 :=
    { toFun := f, invFun := g, left_inv := hgf, right_inv := hfg,
      continuous_toFun := f.continuous_of_finiteDimensional,
      continuous_invFun := g.continuous_of_finiteDimensional }
  { m := t.m
    cells := fun i => (t.cells i).map f hfinj
    union_eq := by
      simp_rw [solid_map]
      rw [← Set.image_iUnion, t.union_eq, hR]
    interiors_disjoint := by
      intro i j hij
      have himg : ∀ k, interior (f '' solid (t.cells k)) = f '' interior (solid (t.cells k)) :=
        fun k => (hom.image_interior (solid (t.cells k))).symm
      simp_rw [solid_map, himg, ← Set.image_inter hfinj, t.interiors_disjoint i j hij,
        Set.image_empty]
    face_to_face := by
      intro i j hij
      obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩ := t.face_to_face i j hij
      constructor
      · exact ⟨s, by
          rw [faceSet_map, hs, solid_map, solid_map, Set.image_inter hfinj]⟩
      · exact ⟨s', by
          rw [faceSet_map, hs', solid_map, solid_map, Set.image_inter hfinj]⟩ }

@[simp]
theorem mapTriangulation_m {R R' : Set Pt2} (t : Triangulation R) (f g : Pt2 →ᵃ[ℝ] Pt2)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) (hR : f '' R = R') :
    (mapTriangulation t f g hgf hfg hR).m = t.m := rfl

/-- The linear map of the plane sending `(1,0)` to `u` and `(0,1)` to `uᵀ`. -/
noncomputable def sqLin (u : Pt2) : Pt2 →ₗ[ℝ] Pt2 :=
  Matrix.toLin' !![u 0, -(u 1); u 1, u 0]

/-- The inverse of `sqLin u`, for `u ≠ 0`. -/
noncomputable def sqLinInv (u : Pt2) : Pt2 →ₗ[ℝ] Pt2 :=
  Matrix.toLin' !![u 0 / (u 0 ^ 2 + u 1 ^ 2), u 1 / (u 0 ^ 2 + u 1 ^ 2);
    -(u 1) / (u 0 ^ 2 + u 1 ^ 2), u 0 / (u 0 ^ 2 + u 1 ^ 2)]

theorem sqLin_apply (u x : Pt2) :
    sqLin u x = pt (u 0 * x 0 - u 1 * x 1) (u 1 * x 0 + u 0 * x 1) := by
  ext i
  fin_cases i <;> (simp [sqLin, Matrix.toLin'_apply, Matrix.mulVec, pt, Matrix.vecHead,
    Matrix.vecTail]; try ring)

theorem sqLinInv_apply (u x : Pt2) :
    sqLinInv u x = pt ((u 0 * x 0 + u 1 * x 1) / (u 0 ^ 2 + u 1 ^ 2))
      ((-(u 1) * x 0 + u 0 * x 1) / (u 0 ^ 2 + u 1 ^ 2)) := by
  ext i
  fin_cases i <;> simp [sqLinInv, Matrix.toLin'_apply, Matrix.mulVec, pt, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- The affine map of the plane taking the unit square onto the square with corner `c`
and side vector `u`. -/
noncomputable def sqAff (c u : Pt2) : Pt2 →ᵃ[ℝ] Pt2 :=
  (AffineEquiv.constVAdd ℝ Pt2 c).toAffineMap.comp (sqLin u).toAffineMap

/-- The inverse affine map, taking the square with corner `c` and side vector `u` onto
the unit square. -/
noncomputable def sqAffInv (c u : Pt2) : Pt2 →ᵃ[ℝ] Pt2 :=
  (AffineEquiv.constVAdd ℝ Pt2 (-(sqLinInv u c))).toAffineMap.comp (sqLinInv u).toAffineMap

theorem sqAff_apply (c u x : Pt2) : sqAff c u x = c + sqLin u x := rfl

theorem sqAffInv_apply (c u x : Pt2) :
    sqAffInv c u x = -(sqLinInv u c) + sqLinInv u x := rfl

variable {c u : Pt2}

theorem sq_d_ne_zero (hu : u ≠ 0) : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
  intro h
  apply hu
  have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

theorem sqLinInv_sqLin (hu : u ≠ 0) (x : Pt2) : sqLinInv u (sqLin u x) = x := by
  have hd := sq_d_ne_zero hu
  ext i
  fin_cases i <;> simp [sqLinInv_apply, sqLin_apply, pt] <;> field_simp <;> ring

theorem sqLin_sqLinInv (hu : u ≠ 0) (x : Pt2) : sqLin u (sqLinInv u x) = x := by
  have hd := sq_d_ne_zero hu
  ext i
  fin_cases i <;> simp [sqLinInv_apply, sqLin_apply, pt] <;> field_simp <;> ring

theorem sqAffInv_sqAff (hu : u ≠ 0) (x : Pt2) : sqAffInv c u (sqAff c u x) = x := by
  rw [sqAffInv_apply, sqAff_apply, map_add, sqLinInv_sqLin hu]
  abel

theorem sqAff_sqAffInv (hu : u ≠ 0) (x : Pt2) : sqAff c u (sqAffInv c u x) = x := by
  rw [sqAff_apply, sqAffInv_apply, map_add, map_neg, sqLin_sqLinInv hu, sqLin_sqLinInv hu]
  abel

/-- The determinant of a triangle is divided by `|u|²` by `sqAffInv c u`. -/
theorem det2_sqAffInv (hu : u ≠ 0) (x y z : Pt2) :
    det2 (sqAffInv c u x) (sqAffInv c u y) (sqAffInv c u z)
      = det2 x y z / (u 0 ^ 2 + u 1 ^ 2) := by
  have hd := sq_d_ne_zero hu
  simp only [det2, sqAffInv_apply, sqLinInv_apply, Pi.add_apply, Pi.neg_apply, pt,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- `sqAffInv c u` divides all areas by `|u|²`. -/
theorem area_map_sqAffInv (hu : u ≠ 0) (T : PlaneTriangle)
    (hinj : Function.Injective (sqAffInv c u)) :
    area (T.map (sqAffInv c u) hinj) = area T / |u 0 ^ 2 + u 1 ^ 2| := by
  rw [area_eq_det2, area_eq_det2]
  have hpts : ∀ j : Fin 3, (T.map (sqAffInv c u) hinj).points j = sqAffInv c u (T.points j) :=
    fun _ => rfl
  rw [hpts, hpts, hpts, det2_sqAffInv hu, abs_div]
  ring

/-- The affine map `sqAffInv c u` takes the square with corner `c` and side vector `u`
onto the unit square. -/
theorem sqAffInv_image_square (hu : u ≠ 0) :
    sqAffInv c u '' (convexHull ℝ ({c, c + u, c + u + rot90 u, c + rot90 u} : Set Pt2))
      = unitSquare := by
  have hd := sq_d_ne_zero hu
  rw [AffineMap.image_convexHull, unitSquare]
  congr 1
  have h0 : sqAffInv c u c = pt 0 0 := by
    rw [sqAffInv_apply]
    ext i; fin_cases i <;> simp [pt]
  have h1 : sqAffInv c u (c + u) = pt 1 0 := by
    rw [sqAffInv_apply]
    ext i
    fin_cases i <;> simp [sqLinInv_apply, pt] <;> field_simp <;> ring
  have h2 : sqAffInv c u (c + u + rot90 u) = pt 1 1 := by
    rw [sqAffInv_apply]
    ext i
    fin_cases i <;> simp [sqLinInv_apply, pt, rot90, Matrix.vecHead, Matrix.vecTail] <;> field_simp <;> ring
  have h3 : sqAffInv c u (c + rot90 u) = pt 0 1 := by
    rw [sqAffInv_apply]
    ext i
    fin_cases i <;> simp [sqLinInv_apply, pt, rot90, Matrix.vecHead, Matrix.vecTail] <;> field_simp <;> ring
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
    h0, h1, h2, h3]

end Transport

/-- **Theorem 4.3 (Monsky).** Let `S` be a square in the plane.  If a triangulation of
`S` into `m` triangles of equal area is given, then `m` is even. -/
theorem monsky {S : Set Pt2} (hS : IsSquareRegion S) (t : Triangulation S)
    (ht : IsEqui t) : Even t.m := by
  obtain ⟨c, u, hu, rfl⟩ := hS
  have hgf : ∀ x, sqAff c u (sqAffInv c u x) = x := sqAff_sqAffInv hu
  have hfg : ∀ x, sqAffInv c u (sqAff c u x) = x := sqAffInv_sqAff hu
  have hinj : Function.Injective (sqAffInv c u) := fun x y h => by
    rw [← hgf x, ← hgf y]; exact congrArg (sqAff c u) h
  set t' := mapTriangulation t (sqAffInv c u) (sqAff c u) hgf hfg
    (sqAffInv_image_square hu) with ht'
  have hequi : IsEqui t' := by
    intro i j
    have hi : t'.cells i = (t.cells i).map (sqAffInv c u) hinj := rfl
    have hj : t'.cells j = (t.cells j).map (sqAffInv c u) hinj := rfl
    rw [hi, hj, area_map_sqAffInv hu, area_map_sqAffInv hu, ht i j]
  have hEven := monsky_unitSquare t' hequi
  simpa using hEven

/-- **Theorem 1.1 = Theorem 4.3 (Monsky), restated.** A square in the plane admits no
equidissection by triangulation into an odd number of triangles. -/
theorem monsky' {S : Set Pt2} (hS : IsSquareRegion S) (m : ℕ) (hm : Odd m) :
    ¬ ∃ t : Triangulation S, t.m = m ∧ IsEqui t := by
  rintro ⟨t, rfl, ht⟩
  exact (Nat.not_odd_iff_even.2 (monsky hS t ht)) hm

end Monsky
