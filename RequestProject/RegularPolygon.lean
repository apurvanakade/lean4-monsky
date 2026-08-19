import RequestProject.Monsky
import RequestProject.SimplexDissection

/-!
# The regular `n`-gon and its fan decomposition

This file develops the plane geometry needed for Theorem 4.6 (Kasimatis) in
`RequestProject/Generalizations.lean`: the regular `n`-gon `Monsky.regularNGon n`
inscribed in the unit circle, the `n` triangles of the fan joining its centre to its
vertices (`Monsky.fanSimplex`), and the facts that these triangles have equal areas,
cover the polygon and have pairwise disjoint interiors.
-/

namespace Monsky

open scoped Classical

open Affine Sperner MeasureTheory Matrix Real

noncomputable def circlePt (t : ℝ) : Pt2 := pt (Real.cos t) (Real.sin t)

noncomputable def ngonAngle (n : ℕ) : ℝ := 2 * Real.pi / n

noncomputable def ngonVertex (n : ℕ) (k : ℕ) : Pt2 :=
  pt (Real.cos (2 * Real.pi * k / n)) (Real.sin (2 * Real.pi * k / n))

theorem ngonVertex_eq (n k : ℕ) : ngonVertex n k = circlePt (k * ngonAngle n) := by
  have h : 2 * Real.pi * k / n = (k : ℝ) * ngonAngle n := by unfold ngonAngle; ring
  unfold ngonVertex circlePt
  rw [h]

noncomputable def ngonMatrix (n k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos (k * ngonAngle n), Real.cos ((k+1) * ngonAngle n)],
              ![Real.sin (k * ngonAngle n), Real.sin ((k+1) * ngonAngle n)]]

theorem det_ngonMatrix (n k : ℕ) : (ngonMatrix n k).det = Real.sin (ngonAngle n) := by
  rw [Matrix.det_fin_two]
  simp only [ngonMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have : Real.sin (ngonAngle n) = Real.sin ((k+1) * ngonAngle n - k * ngonAngle n) := by
    ring_nf
  rw [this, Real.sin_sub]
  ring

theorem ngonMatrix_col (n k : ℕ) : (ngonMatrix n k)ᵀ 0 = circlePt (k * ngonAngle n) ∧
    (ngonMatrix n k)ᵀ 1 = circlePt ((k+1) * ngonAngle n) := by
  constructor <;> · funext a; fin_cases a <;> simp [ngonMatrix, circlePt, pt]

theorem ngonMatrix_mulVec (n k : ℕ) (c : Pt 2) :
    (ngonMatrix n k).mulVec c
      = c 0 • circlePt (k * ngonAngle n) + c 1 • circlePt ((k+1) * ngonAngle n) := by
  funext a
  fin_cases a <;>
    simp [Matrix.mulVec, dotProduct, ngonMatrix, circlePt, pt, Fin.sum_univ_two, mul_comm]

theorem range_affPoints_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Set.range (affPoints (0 : Pt 2) M) = {0, Mᵀ 0, Mᵀ 1} := by
  have e1 : affPoints (0 : Pt 2) M 1 = Mᵀ 0 := by
    rw [show (1 : Fin 3) = Fin.succ 0 from rfl, affPoints_succ, zero_add]
  have e2 : affPoints (0 : Pt 2) M 2 = Mᵀ 1 := by
    rw [show (2 : Fin 3) = Fin.succ 1 from rfl, affPoints_succ, zero_add]
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl e1)
    · exact Or.inr (Or.inr e2)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, e1⟩
    · exact ⟨2, e2⟩

variable {n : ℕ}

theorem ngonAngle_pos (hn : 3 ≤ n) : 0 < ngonAngle n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  unfold ngonAngle
  positivity

theorem ngonAngle_lt_pi (hn : 3 ≤ n) : ngonAngle n < π := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  unfold ngonAngle
  rw [div_lt_iff₀ hn0]
  nlinarith [Real.pi_pos]

theorem sin_ngonAngle_pos (hn : 3 ≤ n) : 0 < Real.sin (ngonAngle n) :=
  Real.sin_pos_of_pos_of_lt_pi (ngonAngle_pos hn) (ngonAngle_lt_pi hn)

theorem det_ngonMatrix_ne_zero (hn : 3 ≤ n) (k : ℕ) : (ngonMatrix n k).det ≠ 0 := by
  rw [det_ngonMatrix]
  exact ne_of_gt (sin_ngonAngle_pos hn)

/-- The `k`-th triangle of the fan decomposition of the regular `n`-gon. -/
noncomputable def fanSimplex (hn : 3 ≤ n) (k : ℕ) : Simplex ℝ Pt2 2 :=
  affSimplex 0 (ngonMatrix n k) (det_ngonMatrix_ne_zero hn k)

theorem solid_fanSimplex (hn : 3 ≤ n) (k : ℕ) :
    solid (fanSimplex hn k) = convexHull ℝ {0, ngonVertex n k, ngonVertex n (k+1)} := by
  have h1 : solid (fanSimplex hn k)
      = convexHull ℝ (Set.range (affPoints (0 : Pt 2) (ngonMatrix n k))) := rfl
  rw [h1, range_affPoints_two]
  congr 1
  rw [(ngonMatrix_col n k).1, (ngonMatrix_col n k).2, ngonVertex_eq, ngonVertex_eq]
  norm_num

theorem solid_fanSimplex_image (hn : 3 ≤ n) (k : ℕ) :
    solid (fanSimplex hn k) = affPt 0 (ngonMatrix n k) '' deltaSet 2 :=
  solid_affSimplex _ _ _

theorem volume_solid_fanSimplex (hn : 3 ≤ n) (k : ℕ) :
    volume (solid (fanSimplex hn k))
      = ENNReal.ofReal (Real.sin (ngonAngle n)) * volume (deltaSet 2) := by
  rw [fanSimplex, volume_solid_affSimplex, det_ngonMatrix,
    abs_of_pos (sin_ngonAngle_pos hn)]

/-- The key trigonometric identity: `sin (β - t) v(α) + sin (t - α) v(β) = sin (β - α) v(t)`. -/
theorem circlePt_combo (a b t : ℝ) :
    Real.sin (b - t) • circlePt a + Real.sin (t - a) • circlePt b
      = Real.sin (b - a) • circlePt t := by
  funext i
  fin_cases i <;> simp [circlePt, pt, Real.sin_sub] <;> ring

/-- The scalar product of the plane. -/
def dotp (x y : Pt2) : ℝ := x 0 * y 0 + x 1 * y 1

theorem dotp_circlePt (a b : ℝ) : dotp (circlePt a) (circlePt b) = Real.cos (a - b) := by
  simp [dotp, circlePt, pt, Real.cos_sub]

theorem isLinearMap_dotp (y : Pt2) : IsLinearMap ℝ (fun x : Pt2 => dotp x y) where
  map_add := by intro x z; simp [dotp]; ring
  map_smul := by intro c x; simp [dotp]; ring

/-- Polar coordinates: every point of the plane is `r • circlePt t` with `r ≥ 0` and
`t ∈ [0, 2π)`. -/
theorem exists_polar (x : Pt2) :
    ∃ r t : ℝ, 0 ≤ r ∧ 0 ≤ t ∧ t < 2 * π ∧ x = r • circlePt t := by
  by_cases hx : x = 0
  · exact ⟨0, 0, le_refl _, le_refl _, by positivity, by simp [hx]⟩
  · set z : ℂ := ⟨x 0, x 1⟩ with hzdef
    have hz : z ≠ 0 := by
      intro h
      apply hx
      funext i
      have h0 : z.re = 0 := by rw [h]; rfl
      have h1 : z.im = 0 := by rw [h]; rfl
      fin_cases i
      · exact h0
      · exact h1
    have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
    set t0 : ℝ := z.arg with ht0
    refine ⟨‖z‖, if t0 < 0 then t0 + 2 * π else t0, le_of_lt hr, ?_, ?_, ?_⟩
    · split
      · have := Complex.neg_pi_lt_arg z
        have hp := Real.pi_pos
        rw [← ht0] at this
        linarith
      · linarith [not_lt.1 (by assumption : ¬ t0 < 0)]
    · split
      · have := Complex.arg_le_pi z
        have hp := Real.pi_pos
        rw [← ht0] at this
        linarith
      · have := Complex.arg_le_pi z
        have hp := Real.pi_pos
        rw [← ht0] at this
        linarith
    · have hcos : Real.cos (if t0 < 0 then t0 + 2 * π else t0) = z.re / ‖z‖ := by
        split
        · rw [Real.cos_add_two_pi, ht0, Complex.cos_arg hz]
        · rw [ht0, Complex.cos_arg hz]
      have hsin : Real.sin (if t0 < 0 then t0 + 2 * π else t0) = z.im / ‖z‖ := by
        split
        · rw [Real.sin_add_two_pi, ht0, Complex.sin_arg]
        · rw [ht0, Complex.sin_arg]
      funext i
      fin_cases i
      · show x 0 = ‖z‖ * Real.cos _
        rw [hcos]
        field_simp
        rfl
      · show x 1 = ‖z‖ * Real.sin _
        rw [hsin]
        field_simp
        rfl

theorem cos_le_cos_of_mem {a t : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ t)
    (h2 : t ≤ 2 * π - a) : Real.cos t ≤ Real.cos a := by
  rcases le_or_gt t π with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 h h1
  · rw [← Real.cos_two_pi_sub t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)

theorem ngonAngle_mul (hn : 3 ≤ n) : (n : ℝ) * ngonAngle n = 2 * π := by
  have hn0 : (0 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold ngonAngle
  field_simp

theorem cos_vertex_le (hn : 3 ≤ n) (j k : ℕ) :
    Real.cos ((j : ℝ) * ngonAngle n - ((k : ℝ) * ngonAngle n + ngonAngle n / 2))
      ≤ Real.cos (ngonAngle n / 2) := by
  have hn0 : (0 : ℤ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have hΔpos := ngonAngle_pos hn
  have hΔpi := ngonAngle_lt_pi hn
  have hnΔ := ngonAngle_mul hn
  set d : ℤ := (j : ℤ) - k with hd
  have hsplit : (n : ℤ) * (d / n) + d % n = d := Int.mul_ediv_add_emod d n
  have he0 : 0 ≤ d % n := Int.emod_nonneg d (ne_of_gt hn0)
  have hen : d % n < n := Int.emod_lt_of_pos d hn0
  have harg : (j : ℝ) * ngonAngle n - ((k : ℝ) * ngonAngle n + ngonAngle n / 2)
      = ((d % n : ℤ) * ngonAngle n - ngonAngle n / 2) + ((d / n : ℤ) : ℝ) * (2 * π) := by
    have hcast : ((d : ℤ) : ℝ) = ((n : ℤ) : ℝ) * ((d / n : ℤ) : ℝ) + ((d % n : ℤ) : ℝ) := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) hsplit.symm
    have hj : (j : ℝ) - (k : ℝ) = ((d : ℤ) : ℝ) := by rw [hd]; push_cast; ring
    rw [← hnΔ]
    push_cast at hcast ⊢
    nlinarith [hcast, hj]
  rw [harg, Real.cos_add_int_mul_two_pi]
  rcases eq_or_lt_of_le he0 with he | he
  · rw [← he]
    simp
  · refine cos_le_cos_of_mem (by linarith) ?_ ?_
    · have h1 : (1 : ℝ) ≤ ((d % n : ℤ) : ℝ) := by exact_mod_cast he
      nlinarith
    · have h1 : ((d % n : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hen
      nlinarith


theorem geom_sum_ngon (hn : 3 ≤ n) :
    ∑ k ∈ Finset.range n, Complex.exp ((((k : ℝ) * ngonAngle n : ℝ) : ℂ) * Complex.I) = 0 := by
  set z : ℂ := Complex.exp ((ngonAngle n : ℝ) * Complex.I) with hz
  have hzk : ∀ k : ℕ, z ^ k = Complex.exp ((((k : ℝ) * ngonAngle n : ℝ) : ℂ) * Complex.I) := by
    intro k
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hzn : z ^ n = 1 := by
    rw [hzk n, ngonAngle_mul hn]
    have h : (((2 * π : ℝ)) : ℂ) * Complex.I = (2 * π : ℂ) * Complex.I := by push_cast; ring
    rw [h]
    simp [Complex.exp_two_pi_mul_I]
  have hzne : z ≠ 1 := by
    intro h
    rw [hz, Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have h2 : ((ngonAngle n : ℝ) : ℂ) * Complex.I = ((m : ℂ) * (2 * π)) * Complex.I := by
      rw [hm]; ring
    have h3 : ((ngonAngle n : ℝ) : ℂ) = (m : ℂ) * (2 * π) :=
      mul_right_cancel₀ Complex.I_ne_zero h2
    have hreal : ngonAngle n = (m : ℝ) * (2 * π) := by exact_mod_cast h3
    have h1 := ngonAngle_pos hn
    have h2' := ngonAngle_lt_pi hn
    have hpi := Real.pi_pos
    rcases lt_trichotomy (m : ℝ) 0 with hm0 | hm0 | hm0
    · nlinarith
    · rw [hm0] at hreal; linarith
    · have hm1 : (0 : ℤ) < m := by exact_mod_cast hm0
      have hm2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith
  have hsum : ∑ k ∈ Finset.range n, z ^ k = 0 := by
    have h := geom_sum_mul z n
    rw [hzn, sub_self] at h
    rcases mul_eq_zero.1 h with h' | h'
    · exact h'
    · exact absurd (sub_eq_zero.1 h') hzne
  rw [← hsum]
  exact (Finset.sum_congr rfl fun k _ => (hzk k).symm)

theorem sum_cos_ngon (hn : 3 ≤ n) :
    ∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * ngonAngle n) = 0 := by
  have h0 : ∑ k ∈ Finset.range n,
      (Complex.exp ((((k : ℝ) * ngonAngle n : ℝ) : ℂ) * Complex.I)).re = 0 := by
    rw [← Complex.re_sum, geom_sum_ngon hn, Complex.zero_re]
  rw [← h0]
  exact Finset.sum_congr rfl fun k _ => (Complex.exp_ofReal_mul_I_re _).symm

theorem sum_sin_ngon (hn : 3 ≤ n) :
    ∑ k ∈ Finset.range n, Real.sin ((k : ℝ) * ngonAngle n) = 0 := by
  have h0 : ∑ k ∈ Finset.range n,
      (Complex.exp ((((k : ℝ) * ngonAngle n : ℝ) : ℂ) * Complex.I)).im = 0 := by
    rw [← Complex.im_sum, geom_sum_ngon hn, Complex.zero_im]
  rw [← h0]
  exact Finset.sum_congr rfl fun k _ => (Complex.exp_ofReal_mul_I_im _).symm

theorem sum_circlePt (hn : 3 ≤ n) :
    ∑ k ∈ Finset.range n, circlePt ((k : ℝ) * ngonAngle n) = 0 := by
  funext i
  rw [Finset.sum_apply, show (0 : Pt2) i = 0 from rfl]
  fin_cases i
  · simpa [circlePt, pt] using sum_cos_ngon hn
  · simpa [circlePt, pt] using sum_sin_ngon hn

/-- The regular `n`-gon inscribed in the unit circle, with a vertex at `(1, 0)`. -/
noncomputable def regularNGon (n : ℕ) : Set Pt2 :=
  convexHull ℝ (Set.range fun k : Fin n => ngonVertex n k)

theorem ngonVertex_mem_regularNGon (k : Fin n) : ngonVertex n k ∈ regularNGon n :=
  subset_convexHull ℝ _ ⟨k, rfl⟩

theorem sum_ngonVertex (hn : 3 ≤ n) : ∑ k : Fin n, ngonVertex n (k : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ngonVertex n k) n, ← sum_circlePt hn]
  exact Finset.sum_congr rfl fun k _ => ngonVertex_eq n k

theorem zero_mem_regularNGon (hn : 3 ≤ n) : (0 : Pt2) ∈ regularNGon n := by
  have hn0 : (0 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmem := Finset.centerMass_mem_convexHull (R := ℝ) (Finset.univ : Finset (Fin n))
    (w := fun _ => (1 : ℝ)) (fun i _ => zero_le_one)
    (by simpa using hn0)
    (z := fun k : Fin n => ngonVertex n (k : ℕ))
    (fun i _ => Set.mem_range_self i)
  have hcm : (Finset.univ : Finset (Fin n)).centerMass (fun _ => (1 : ℝ))
      (fun k : Fin n => ngonVertex n (k : ℕ)) = 0 := by
    rw [Finset.centerMass]
    simp only [one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    rw [sum_ngonVertex hn, smul_zero]
  rw [hcm] at hmem
  exact hmem


theorem circlePt_add_int_mul_two_pi (t : ℝ) (m : ℤ) :
    circlePt (t + m * (2 * π)) = circlePt t := by
  funext i
  fin_cases i <;>
    simp [circlePt, pt, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem ngonVertex_mod (hn : 3 ≤ n) (k : ℕ) : ngonVertex n k = ngonVertex n (k % n) := by
  rw [ngonVertex_eq, ngonVertex_eq]
  have hkn : (k : ℝ) = (n : ℝ) * ((k / n : ℕ) : ℝ) + ((k % n : ℕ) : ℝ) := by
    exact_mod_cast congrArg (fun j : ℕ => (j : ℝ)) (Nat.div_add_mod k n).symm
  have hstep : (k : ℝ) * ngonAngle n
      = ((k % n : ℕ) : ℝ) * ngonAngle n + ((k / n : ℕ) : ℤ) * (2 * π) := by
    have hc : (((k / n : ℕ) : ℤ) : ℝ) = ((k / n : ℕ) : ℝ) := by norm_cast
    rw [← ngonAngle_mul hn, hc]
    linear_combination ngonAngle n * hkn
  rw [hstep, circlePt_add_int_mul_two_pi]

theorem convex_regularNGon : Convex ℝ (regularNGon n) := convex_convexHull ℝ _

theorem ngonVertex_mem (hn : 3 ≤ n) (k : ℕ) : ngonVertex n k ∈ regularNGon n := by
  rw [ngonVertex_mod hn k]
  exact ngonVertex_mem_regularNGon ⟨k % n, Nat.mod_lt _ (by omega)⟩

theorem solid_fanSimplex_subset (hn : 3 ≤ n) (k : ℕ) :
    solid (fanSimplex hn k) ⊆ regularNGon n := by
  rw [solid_fanSimplex]
  refine convexHull_min ?_ convex_regularNGon
  rintro y (rfl | rfl | rfl)
  · exact zero_mem_regularNGon hn
  · exact ngonVertex_mem hn k
  · exact ngonVertex_mem hn (k + 1)

theorem regularNGon_subset_halfplane (hn : 3 ≤ n) (k : ℕ) :
    regularNGon n ⊆ {x : Pt2 |
      dotp x (circlePt ((k : ℝ) * ngonAngle n + ngonAngle n / 2))
        ≤ Real.cos (ngonAngle n / 2)} := by
  refine convexHull_min ?_ (convex_halfSpace_le (isLinearMap_dotp _) _)
  rintro _ ⟨j, rfl⟩
  show dotp (ngonVertex n (j : ℕ)) _ ≤ _
  rw [ngonVertex_eq, dotp_circlePt]
  exact cos_vertex_le hn j k


theorem sin_sub_add_sin (h u : ℝ) :
    Real.sin (2 * h - u) + Real.sin u = 2 * Real.sin h * Real.cos (u - h) := by
  rw [Real.sin_sub, Real.cos_sub, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination (-2 * Real.sin u) * (Real.sin_sq_add_cos_sq h)

theorem mem_solid_fanSimplex_of_sector (hn : 3 ≤ n) (k : ℕ) {x : Pt2} {r t : ℝ}
    (hr : 0 ≤ r) (hx : x = r • circlePt t)
    (h1 : (k : ℝ) * ngonAngle n ≤ t) (h2 : t ≤ ((k : ℝ) + 1) * ngonAngle n)
    (hhp : dotp x (circlePt ((k : ℝ) * ngonAngle n + ngonAngle n / 2))
      ≤ Real.cos (ngonAngle n / 2)) :
    x ∈ solid (fanSimplex hn k) := by
  set D := ngonAngle n with hD
  have hDpos := ngonAngle_pos hn
  have hDpi := ngonAngle_lt_pi hn
  have hsinD : 0 < Real.sin D := sin_ngonAngle_pos hn
  have hhalf : 0 < Real.cos (D / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsinhalf : 0 < Real.sin (D / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set a : ℝ := r * Real.sin (((k : ℝ) + 1) * D - t) / Real.sin D with ha
  set b : ℝ := r * Real.sin (t - (k : ℝ) * D) / Real.sin D with hb
  have hsa : 0 ≤ Real.sin (((k : ℝ) + 1) * D - t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by nlinarith)
  have hsb : 0 ≤ Real.sin (t - (k : ℝ) * D) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by nlinarith)
  have hanneg : 0 ≤ a := by
    rw [ha]
    positivity
  have hbnneg : 0 ≤ b := by
    rw [hb]
    positivity
  -- the sum bound
  have hdot : dotp x (circlePt ((k : ℝ) * D + D / 2))
      = r * Real.cos (t - ((k : ℝ) * D + D / 2)) := by
    rw [hx]
    simp only [dotp, circlePt, pt, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.cos_sub]
    ring
  have hid : Real.sin (((k : ℝ) + 1) * D - t) + Real.sin (t - (k : ℝ) * D)
      = 2 * Real.sin (D / 2) * Real.cos (t - ((k : ℝ) * D + D / 2)) := by
    have e1 : ((k : ℝ) + 1) * D - t = 2 * (D / 2) - (t - (k : ℝ) * D) := by ring
    have e2 : t - (k : ℝ) * D - D / 2 = t - ((k : ℝ) * D + D / 2) := by ring
    rw [e1, sin_sub_add_sin, e2]
  have hsum : a + b ≤ 1 := by
    have hD2 : Real.sin D = 2 * Real.sin (D / 2) * Real.cos (D / 2) := by
      have : D = 2 * (D / 2) := by ring
      rw [this, Real.sin_two_mul]
      ring_nf
    have hmul : r * Real.cos (t - ((k : ℝ) * D + D / 2)) ≤ Real.cos (D / 2) := by
      rw [hdot] at hhp
      exact hhp
    rw [ha, hb, ← add_div, div_le_one hsinD, ← mul_add, hid, hD2]
    nlinarith [hsinhalf, hmul]
  rw [solid_fanSimplex_image hn k]
  refine ⟨![a, b], ⟨?_, ?_⟩, ?_⟩
  · intro j
    fin_cases j
    · exact hanneg
    · exact hbnneg
  · rw [Fin.sum_univ_two]
    simpa using hsum
  · rw [hx, affPt]
    simp only [zero_add]
    rw [ngonMatrix_mulVec]
    have hcombo := circlePt_combo ((k : ℝ) * D) (((k : ℝ) + 1) * D) t
    have hdiff : ((k : ℝ) + 1) * D - (k : ℝ) * D = D := by ring
    rw [hdiff] at hcombo
    have hc0 : (![a, b] : Pt 2) 0 = a := rfl
    have hc1 : (![a, b] : Pt 2) 1 = b := rfl
    rw [hc0, hc1, ha, hb]
    have hkey : (r * Real.sin (((k : ℝ) + 1) * D - t) / Real.sin D) • circlePt ((k : ℝ) * D)
        + (r * Real.sin (t - (k : ℝ) * D) / Real.sin D) • circlePt (((k : ℝ) + 1) * D)
        = (r / Real.sin D) • (Real.sin (((k : ℝ) + 1) * D - t) • circlePt ((k : ℝ) * D)
          + Real.sin (t - (k : ℝ) * D) • circlePt (((k : ℝ) + 1) * D)) := by
      rw [smul_add, smul_smul, smul_smul]
      congr 1 <;> · congr 1; field_simp
    rw [hkey, hcombo, smul_smul]
    congr 1
    field_simp


theorem exists_sector (hn : 3 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2 * π) :
    ∃ k : ℕ, k < n ∧ (k : ℝ) * ngonAngle n ≤ t ∧ t ≤ ((k : ℝ) + 1) * ngonAngle n := by
  have hD : 0 < ngonAngle n := ngonAngle_pos hn
  have hnD := ngonAngle_mul hn
  have hq : 0 ≤ t / ngonAngle n := div_nonneg ht0 (le_of_lt hD)
  refine ⟨⌊t / ngonAngle n⌋₊, ?_, ?_, ?_⟩
  · rw [Nat.floor_lt hq, div_lt_iff₀ hD, hnD]
    exact ht2
  · have h := Nat.floor_le hq
    rw [le_div_iff₀ hD] at h
    exact h
  · have h := Nat.lt_floor_add_one (t / ngonAngle n)
    rw [div_lt_iff₀ hD] at h
    exact le_of_lt h

theorem iUnion_solid_fanSimplex (hn : 3 ≤ n) :
    (⋃ k : Fin n, solid (fanSimplex hn (k : ℕ))) = regularNGon n := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun k => solid_fanSimplex_subset hn (k : ℕ)
  · intro x hx
    obtain ⟨r, t, hr, ht0, ht2, hxrt⟩ := exists_polar x
    obtain ⟨k, hkn, hk1, hk2⟩ := exists_sector hn ht0 ht2
    refine Set.mem_iUnion.2 ⟨⟨k, hkn⟩, ?_⟩
    exact mem_solid_fanSimplex_of_sector hn k hr hxrt hk1 hk2
      (regularNGon_subset_halfplane hn k hx)

/-- The determinant (cross product) of two vectors of the plane. -/
def crossp (x y : Pt2) : ℝ := x 0 * y 1 - x 1 * y 0

theorem crossp_circlePt (a b : ℝ) : crossp (circlePt a) (circlePt b) = Real.sin (b - a) := by
  simp [crossp, circlePt, pt, Real.sin_sub]
  ring

theorem crossp_self (x : Pt2) : crossp x x = 0 := by simp [crossp]; ring

theorem crossp_smul_right (x y : Pt2) (r : ℝ) : crossp x (r • y) = r * crossp x y := by
  simp [crossp]; ring

theorem crossp_smul_left (x y : Pt2) (r : ℝ) : crossp (r • x) y = r * crossp x y := by
  simp [crossp]; ring

theorem crossp_right_comb (x y z : Pt2) (p q : ℝ) :
    crossp x (p • y + q • z) = p * crossp x y + q * crossp x z := by
  simp [crossp]; ring

theorem crossp_left_comb (x y z : Pt2) (p q : ℝ) :
    crossp (p • x + q • y) z = p * crossp x z + q * crossp y z := by
  simp [crossp]; ring

theorem interior_deltaSet_pos {m : ℕ} {c : Pt m} (hc : c ∈ interior (deltaSet m)) (j : Fin m) :
    0 < c j := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hc
  obtain ⟨ε, hε, hball⟩ := hc
  have hy : Function.update c j (c j - ε / 2) ∈ deltaSet m := by
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    by_cases h : i = j
    · subst h
      simp only [Function.update_self, Real.dist_eq]
      rw [show c i - ε / 2 - c i = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith
    · rw [Function.update_of_ne h]
      simpa using hε
  have h1 := hy.1 j
  rw [Function.update_self] at h1
  linarith

theorem interior_fanSimplex_crossp (hn : 3 ≤ n) (k : ℕ) {x : Pt2}
    (hx : x ∈ interior (solid (fanSimplex hn k))) :
    0 < crossp (circlePt ((k : ℝ) * ngonAngle n)) x
      ∧ 0 < crossp x (circlePt (((k : ℝ) + 1) * ngonAngle n)) := by
  have hsin := sin_ngonAngle_pos hn
  rw [solid_fanSimplex_image hn k,
    ← image_interior_affPt 0 (ngonMatrix n k) (det_ngonMatrix_ne_zero hn k)] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  have h0 := interior_deltaSet_pos hc 0
  have h1 := interior_deltaSet_pos hc 1
  have hxeq : affPt 0 (ngonMatrix n k) c
      = c 0 • circlePt ((k : ℝ) * ngonAngle n) + c 1 • circlePt (((k : ℝ) + 1) * ngonAngle n) := by
    rw [affPt, zero_add, ngonMatrix_mulVec]
  have hdiff : ((k : ℝ) + 1) * ngonAngle n - (k : ℝ) * ngonAngle n = ngonAngle n := by ring
  rw [hxeq]
  constructor
  · rw [crossp_right_comb, crossp_self, crossp_circlePt, hdiff, mul_zero, zero_add]
    exact mul_pos h1 hsin
  · rw [crossp_left_comb, crossp_self, crossp_circlePt, hdiff, mul_zero, add_zero]
    exact mul_pos h0 hsin

theorem sin_nonpos_of_pi_le {s : ℝ} (h1 : π ≤ s) (h2 : s ≤ 2 * π) : Real.sin s ≤ 0 := by
  have h : Real.sin (s - π) = -Real.sin s := Real.sin_sub_pi s
  have h3 : 0 ≤ Real.sin (s - π) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  linarith [h ▸ h3]

theorem sector_unique_aux {D s : ℝ} (hD : 0 < D)
    (hs1 : D - 2 * π ≤ s) (hs2 : s < 2 * π)
    (h1 : 0 < Real.sin s) (h2 : 0 < Real.sin (D - s)) : 0 < s ∧ s < D := by
  have hpi := Real.pi_pos
  constructor
  · by_contra hcon
    push_neg at hcon
    rcases le_or_gt (-π) s with h | h
    · exact absurd h1 (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le hcon h))
    · have hw : Real.sin (D - s - 2 * π) = Real.sin (D - s) := by
        rw [show D - s - 2 * π = (D - s) + (-1 : ℤ) * (2 * π) by push_cast; ring,
          Real.sin_add_int_mul_two_pi]
      have hle : D - s - 2 * π ≤ 0 := by linarith
      have hge : -π ≤ D - s - 2 * π := by linarith
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hge
      rw [hw] at this
      linarith
  · by_contra hcon
    push_neg at hcon
    rcases le_or_gt s π with h | h
    · have hle : D - s ≤ 0 := by linarith
      have hge : -π ≤ D - s := by linarith
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hge
      linarith
    · have := sin_nonpos_of_pi_le (le_of_lt h) (le_of_lt hs2)
      linarith

theorem interior_fanSimplex_sector (hn : 3 ≤ n) {k : ℕ} (hk : k < n) {x : Pt2} {r t : ℝ}
    (hr : 0 ≤ r) (hxrt : x = r • circlePt t) (ht0 : 0 ≤ t) (ht2 : t < 2 * π)
    (hx : x ∈ interior (solid (fanSimplex hn k))) :
    (k : ℝ) * ngonAngle n < t ∧ t < ((k : ℝ) + 1) * ngonAngle n := by
  obtain ⟨hc1, hc2⟩ := interior_fanSimplex_crossp hn k hx
  rw [hxrt, crossp_smul_right, crossp_circlePt] at hc1
  rw [hxrt, crossp_smul_left, crossp_circlePt] at hc2
  have hrpos : 0 < r := by
    rcases lt_or_eq_of_le hr with h | h
    · exact h
    · rw [← h] at hc1; simp at hc1
  have hs1 : 0 < Real.sin (t - (k : ℝ) * ngonAngle n) := by
    by_contra hcon
    push_neg at hcon
    nlinarith
  have hs2 : 0 < Real.sin (ngonAngle n - (t - (k : ℝ) * ngonAngle n)) := by
    have heq : ngonAngle n - (t - (k : ℝ) * ngonAngle n) = ((k : ℝ) + 1) * ngonAngle n - t := by
      ring
    rw [heq]
    by_contra hcon
    push_neg at hcon
    nlinarith
  have hknD : (k : ℝ) * ngonAngle n ≤ ((n : ℝ) - 1) * ngonAngle n := by
    have : (k : ℝ) ≤ (n : ℝ) - 1 := by
      have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
      linarith
    nlinarith [ngonAngle_pos hn]
  have hnD := ngonAngle_mul hn
  obtain ⟨ha, hb⟩ := sector_unique_aux (ngonAngle_pos hn)
    (by nlinarith) (by nlinarith [ngonAngle_pos hn]) hs1 hs2
  constructor <;> linarith

theorem interior_fanSimplex_disjoint (hn : 3 ≤ n) {k j : ℕ} (hk : k < n) (hj : j < n)
    (hkj : k ≠ j) :
    interior (solid (fanSimplex hn k)) ∩ interior (solid (fanSimplex hn j)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hxk, hxj⟩
  obtain ⟨r, t, hr, ht0, ht2, hxrt⟩ := exists_polar x
  obtain ⟨hk1, hk2⟩ := interior_fanSimplex_sector hn hk hr hxrt ht0 ht2 hxk
  obtain ⟨hj1, hj2⟩ := interior_fanSimplex_sector hn hj hr hxrt ht0 ht2 hxj
  have hD := ngonAngle_pos hn
  rcases lt_or_gt_of_ne hkj with h | h
  · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
    nlinarith
  · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
    nlinarith

/-- **The fan decomposition.** A regular `n`-gon is equidissected into `n` triangles by
joining its centre to its vertices. -/
theorem exists_equidissection_regularNGon_n (hn : 3 ≤ n) :
    ∃ D : SimplexDissection 2 (regularNGon n), D.m = n ∧ D.IsEqui := by
  refine ⟨⟨n, fun k => fanSimplex hn (k : ℕ), iUnion_solid_fanSimplex hn, ?_⟩, rfl, ?_⟩
  · intro i j hij
    exact interior_fanSimplex_disjoint hn i.isLt j.isLt fun h => hij (Fin.ext h)
  · intro i j
    rw [volume_solid_fanSimplex, volume_solid_fanSimplex]

/-- The easy direction of Theorem 4.6: if `n` divides `m` then the regular `n`-gon can be
dissected into `m` triangles of equal area. -/
theorem exists_equidissection_regularNGon {m : ℕ} (hn : 3 ≤ n) (hm : 0 < m) (h : n ∣ m) :
    ∃ D : SimplexDissection 2 (regularNGon n), D.m = m ∧ D.IsEqui := by
  obtain ⟨k, rfl⟩ := h
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hm
    · exact hk
  obtain ⟨D, hDm, hD⟩ := exists_equidissection_regularNGon_n hn
  obtain ⟨D', hD'm, hD'⟩ := SimplexDissection.exists_of_mul (by norm_num) D hD hk
  exact ⟨D', by rw [hD'm, hDm], hD'⟩

end Monsky
