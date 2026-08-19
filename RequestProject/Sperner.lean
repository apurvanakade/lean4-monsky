import Mathlib

/-!
# Sperner's lemma (Sections 2 and 3 of *Sperner's Lemma and Fair Division*)

This file is a formal skeleton for the statement and the inductive proof of Sperner's
lemma as presented in S. Ruangwises, *Sperner's Lemma and Fair Division* (MIT 18.304
seminar paper, 2015), which in turn summarises F. E. Su, *Rental harmony: Sperner's
lemma in fair division*.

Everything is phrased in terms of **simplices** (`Affine.Simplex ℝ (Pt n) n`, i.e.
`n + 1` affinely independent points of `ℝⁿ`) rather than general affine or convex sets:

* `Pt n` -- the ambient space `ℝⁿ`;
* `solid`, `faceSet`, `facetSet` -- the closed simplex spanned by a simplex, the closed
  face spanned by a set of its vertices, and the facet opposite a given vertex;
* Definition 2.3 is `Affine.Simplex` itself, its vertex count recorded as
  `card_vertexSet`;
* Definition 2.4 -- `Triangulation R`: a finite family of `n`-simplices covering a
  region `R ⊆ ℝⁿ`, with pairwise disjoint interiors, meeting face-to-face.  The
  triangulations of an `n`-simplex `S` considered in the paper are the terms of type
  `Triangulation (solid S)`; taking `R` arbitrary means that the same vocabulary
  applies to any triangulated complex (a square, a polygon, a polytope, …), which is
  what the applications need;
* `IsSpernerLabelling` -- the three conditions defining a Sperner labelling of a
  triangulation of a simplex;
* `Triangulation.IsGood` -- an elementary simplex all of whose vertices have different
  colours;
* Lemma 2.1 / Corollary 2.2 -- the two-dimensional (triangle) case;
* Lemma 2.5 / Corollary 2.6 -- the general `n`-dimensional case;
* Section 3 -- the ingredients of the inductive proof: the one-dimensional base case,
  doors, "at most two doors", "good iff exactly one door", "an odd number of doors on
  the boundary", and the handshake/parity count that concludes the induction.

## Simplices first, arbitrary complexes second

The results come in two layers.  The statements of Sections 2 and 3.1--3.3 are about a
triangulation of a *simplex*, as in the paper.  The door-counting step of Section 3.3,
on the other hand, uses nothing about the triangulated region: it is recorded for an
arbitrary triangulated region as `card_goodCells_parity_general`, with the simplex case
`card_goodCells_parity` as a special case, and with the corollary
`exists_good_of_odd_boundaryDoors` which is the form used for regions that are not
simplices (for instance the square in Monsky's theorem).

The applications to fair division (Sections 4 and 5 of the paper) are not formalised
here.

No proofs are given: every statement is left as `sorry`.
-/

namespace Sperner

open scoped Classical

open Affine

/-- The ambient space `ℝⁿ` in which all simplices live. -/
abbrev Pt (n : ℕ) : Type := Fin n → ℝ

/-!
## Simplices, their faces and their facets

**Definition 2.3.** An `n`-simplex is an `n`-dimensional shape consisting of `n + 1`
vertices (and an edge joining every pair of vertices): in Mathlib this is
`Affine.Simplex ℝ (Pt n) k`, a family of `k + 1` affinely independent points.
-/

/-- The solid (closed) simplex spanned by a simplex: the convex hull of its vertices. -/
def solid {n k : ℕ} (S : Simplex ℝ (Pt n) k) : Set (Pt n) :=
  convexHull ℝ (Set.range S.points)

/-- The set of vertices of a simplex. -/
def vertexSet {n k : ℕ} (S : Simplex ℝ (Pt n) k) : Set (Pt n) :=
  Set.range S.points

/-- **Definition 2.3.** A `k`-simplex has exactly `k + 1` (distinct) vertices. -/
theorem card_vertexSet {n k : ℕ} (S : Simplex ℝ (Pt n) k) :
    (vertexSet S).ncard = k + 1 := by
  sorry

/-- The closed face of `S` spanned by the vertices indexed by `s`. -/
def faceSet {n k : ℕ} (S : Simplex ℝ (Pt n) k) (s : Finset (Fin (k + 1))) : Set (Pt n) :=
  convexHull ℝ (S.points '' (s : Set (Fin (k + 1))))

/-- The facet of `S` opposite the vertex `j`: the face spanned by all vertices except
the `j`-th one.  For a `k`-simplex this is a `(k - 1)`-dimensional face. -/
def facetSet {n k : ℕ} (S : Simplex ℝ (Pt n) k) (j : Fin (k + 1)) : Set (Pt n) :=
  faceSet S {j}ᶜ

/-- The collection of all closed faces of a simplex (including the empty face and the
simplex itself). -/
def facesOf {n k : ℕ} (S : Simplex ℝ (Pt n) k) : Set (Set (Pt n)) :=
  Set.range (faceSet S)

/-!
## Definition 2.4: triangulations

**Definition 2.4.** A triangulation of an `n`-dimensional polytope is a subdivision of
the polytope into disjoint `n`-simplices, called the *elementary* `n`-simplices.  As is
standard (and as is used in the proof of the lemma), the subdivision is required to be
face-to-face: two elementary simplices meet in a common face, possibly empty.

The triangulated region is an arbitrary set `R ⊆ ℝⁿ`; the case of the paper, a
triangulation of an `n`-simplex `S`, is `Triangulation (solid S)`.
-/

/-- **Definition 2.4.** A (face-to-face) triangulation of a region `R ⊆ ℝⁿ` into
elementary `n`-simplices; equivalently, a finite `n`-dimensional simplicial complex
whose underlying set is `R`. -/
structure Triangulation {n : ℕ} (R : Set (Pt n)) where
  /-- The number of elementary `n`-simplices. -/
  m : ℕ
  /-- The elementary `n`-simplices of the triangulation. -/
  cells : Fin m → Simplex ℝ (Pt n) n
  /-- The elementary simplices cover `R`. -/
  union_eq : (⋃ i, solid (cells i)) = R
  /-- Two distinct elementary simplices have disjoint interiors. -/
  interiors_disjoint :
    ∀ i j, i ≠ j → interior (solid (cells i)) ∩ interior (solid (cells j)) = ∅
  /-- Two distinct elementary simplices meet in a common (possibly empty) face. -/
  face_to_face :
    ∀ i j, i ≠ j →
      solid (cells i) ∩ solid (cells j) ∈ facesOf (cells i) ∩ facesOf (cells j)

namespace Triangulation

variable {n : ℕ} {R : Set (Pt n)}

/-- The set of vertices of a triangulation: the vertices of its elementary simplices. -/
def vertices (T : Triangulation R) : Set (Pt n) :=
  ⋃ i, vertexSet (T.cells i)

end Triangulation

/-!
## Sperner labellings

A labelling assigns to every point one of the `n + 1` colours `0, 1, …, n`.  Following
the paper, a *Sperner labelling* of a triangulation of the `n`-simplex `S` is one such
that

1. the `n + 1` vertices of `S` all have different colours;
2. every vertex lying on a face of `S` has the same colour as one of the corners of
   that face;
3. the vertices in the interior of `S` may have any colour (no condition).
-/

/-- **Sperner labelling.** Conditions (1) and (2) in the definition of the paper;
condition (3) puts no restriction on interior vertices. -/
structure IsSpernerLabelling {n : ℕ} {S : Simplex ℝ (Pt n) n}
    (T : Triangulation (solid S)) (L : Pt n → Fin (n + 1)) : Prop where
  /-- (1) The `n + 1` vertices of `S` all have different colours. -/
  corners_injective : Function.Injective fun i => L (S.points i)
  /-- (2) A vertex of the triangulation lying on the face of `S` spanned by the corners
  indexed by `s` has the same colour as one of those corners. -/
  faces : ∀ v ∈ T.vertices, ∀ s : Finset (Fin (n + 1)), v ∈ faceSet S s →
    ∃ i ∈ s, L v = L (S.points i)

namespace Triangulation

variable {n : ℕ} {R : Set (Pt n)}

/-- An elementary simplex is *good* when its vertices all have different colours, i.e.
when all `n + 1` colours occur among its `n + 1` vertices. -/
def IsGood (T : Triangulation R) (L : Pt n → Fin (n + 1)) (i : Fin T.m) : Prop :=
  Function.Bijective fun j => L ((T.cells i).points j)

/-- The finite set of good elementary simplices of a labelled triangulation. -/
noncomputable def goodCells (T : Triangulation R) (L : Pt n → Fin (n + 1)) :
    Finset (Fin T.m) :=
  Finset.univ.filter fun i => T.IsGood L i

end Triangulation

/-!
## Lemma 2.5 and Corollary 2.6: the general case
-/

/-- **Lemma 2.5 (Sperner's lemma).** Any Sperner-labelled triangulation of an
`n`-simplex contains an odd number of elementary `n`-simplices having all different
labelled colours. -/
theorem sperner {n : ℕ} {S : Simplex ℝ (Pt n) n} (T : Triangulation (solid S))
    (L : Pt n → Fin (n + 1)) (hL : IsSpernerLabelling T L) :
    Odd (T.goodCells L).card := by
  sorry

/-- **Corollary 2.6.** Any Sperner-labelled triangulation of an `n`-simplex contains at
least one elementary `n`-simplex having all different labelled colours. -/
theorem exists_good {n : ℕ} {S : Simplex ℝ (Pt n) n} (T : Triangulation (solid S))
    (L : Pt n → Fin (n + 1)) (hL : IsSpernerLabelling T L) :
    ∃ i, T.IsGood L i := by
  sorry

/-!
## Lemma 2.1 and Corollary 2.2: the two-dimensional (triangle) case

The two-dimensional case is the special case `n = 2`: a triangulation of a triangle,
with three colours, and the good elementary triangles are those whose three vertices
have three different colours.
-/

/-- **Lemma 2.1.** Any Sperner-labelled triangulation of a triangle must contain an odd
number of elementary triangles having all different labelled colours. -/
theorem sperner_two {S : Simplex ℝ (Pt 2) 2} (T : Triangulation (solid S))
    (L : Pt 2 → Fin 3) (hL : IsSpernerLabelling T L) : Odd (T.goodCells L).card := by
  sorry

/-- **Corollary 2.2.** Any Sperner-labelled triangulation of a triangle must contain at
least one elementary triangle having all different labelled colours. -/
theorem exists_good_two {S : Simplex ℝ (Pt 2) 2} (T : Triangulation (solid S))
    (L : Pt 2 → Fin 3) (hL : IsSpernerLabelling T L) : ∃ i, T.IsGood L i := by
  sorry

/-!
## Section 3: the ingredients of the inductive proof

The proof is by induction on the dimension.  A *door* of an elementary `n`-simplex is
one of its facets whose `n` corners carry the `n` colours `0, 1, …, n - 1` in some
permutation (in the two-dimensional case of the paper: an edge with one green and one
blue endpoint).  The proof combines four observations:

* there is an odd number of doors on the boundary of `S`, since doors can only occur on
  the facet of `S` opposite the corner coloured `n`, where the inductive hypothesis in
  dimension `n - 1` applies;
* an elementary simplex has at most two doors;
* an elementary simplex is good if and only if it has exactly one door;
* in the graph whose vertices are the elementary simplices together with one extra
  vertex `v₀` for the outer face, and whose edges are the doors, the degree of `v₀` is
  odd, hence the number of remaining odd-degree vertices -- that is, of good simplices
  -- is odd.

Only the first of these uses that the triangulated region is a simplex; the other three
hold for a triangulation of an arbitrary region.
-/

/-- A facet of an `n`-simplex is a *door* for the labelling `L` when its `n` vertices
carry exactly the `n` colours different from the last colour `Fin.last n`. -/
def IsDoor {n : ℕ} (L : Pt n → Fin (n + 1)) (c : Simplex ℝ (Pt n) n) (j : Fin (n + 1)) :
    Prop :=
  (fun i => L (c.points i)) '' ({j}ᶜ : Set (Fin (n + 1))) = {Fin.last n}ᶜ

namespace Triangulation

variable {n : ℕ} {R : Set (Pt n)}

/-- The doors of the `i`-th elementary simplex, indexed by the opposite vertex. -/
noncomputable def doors (T : Triangulation R) (L : Pt n → Fin (n + 1)) (i : Fin T.m) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j => IsDoor L (T.cells i) j

/-- The doors lying on the boundary of the triangulated region `R`, indexed by the
elementary simplex they belong to together with the opposite vertex. -/
noncomputable def boundaryDoors (T : Triangulation R) (L : Pt n → Fin (n + 1)) :
    Finset (Fin T.m × Fin (n + 1)) :=
  Finset.univ.filter fun p =>
    IsDoor L (T.cells p.1) p.2 ∧ facetSet (T.cells p.1) p.2 ⊆ frontier R

end Triangulation

/-- **Section 3.1, one-dimensional (line segment) case.** For a Sperner-labelled
triangulation of a `1`-simplex -- a segment whose two endpoints are coloured `0` and
`1` -- the number of elementary segments whose two endpoints have different colours is
odd.  This is the base case of the induction. -/
theorem sperner_one {S : Simplex ℝ (Pt 1) 1} (T : Triangulation (solid S))
    (L : Pt 1 → Fin 2) (hL : IsSpernerLabelling T L) : Odd (T.goodCells L).card := by
  sorry

/-- **Section 3.3, first observation.** An elementary `n`-simplex has at most two
doors.  (Nothing about the triangulated region is used.) -/
theorem card_doors_le_two {n : ℕ} {R : Set (Pt n)} (T : Triangulation R)
    (L : Pt n → Fin (n + 1)) (i : Fin T.m) : (T.doors L i).card ≤ 2 := by
  sorry

/-- **Section 3.3, second observation.** An elementary `n`-simplex is good if and only
if it has exactly one door.  (Nothing about the triangulated region is used.) -/
theorem isGood_iff_card_doors_eq_one {n : ℕ} {R : Set (Pt n)} (T : Triangulation R)
    (L : Pt n → Fin (n + 1)) (i : Fin T.m) :
    T.IsGood L i ↔ (T.doors L i).card = 1 := by
  sorry

/-- **Section 3.3, third observation.** A door on the boundary of the simplex `S` lies
on the facet of `S` opposite the corner carrying the colour `Fin.last n`: no other face
of `S` can carry all of the colours `0, 1, …, n - 1`. -/
theorem boundaryDoor_subset_facetSet {n : ℕ} {S : Simplex ℝ (Pt n) n}
    (T : Triangulation (solid S)) (L : Pt n → Fin (n + 1)) (hL : IsSpernerLabelling T L)
    (p : Fin T.m × Fin (n + 1)) (hp : p ∈ T.boundaryDoors L) :
    ∃ j : Fin (n + 1), L (S.points j) = Fin.last n ∧
      facetSet (T.cells p.1) p.2 ⊆ facetSet S j := by
  sorry

/-- **Section 3.3, fourth observation** (the inductive step proper).  The number of
doors on the boundary of the simplex `S` is odd: they all lie on the facet of `S`
opposite the corner coloured `Fin.last n`, which carries a Sperner-labelled
triangulation of an `(n - 1)`-simplex, so the inductive hypothesis applies to it. -/
theorem odd_card_boundaryDoors {n : ℕ} {S : Simplex ℝ (Pt n) n}
    (T : Triangulation (solid S)) (L : Pt n → Fin (n + 1)) (hL : IsSpernerLabelling T L) :
    Odd (T.boundaryDoors L).card := by
  sorry

/-- **Section 3.3, the counting argument, for a triangulation of a simplex.** Counting
the pairs (elementary simplex, door of it) in two ways -- equivalently, applying the
handshake lemma to the graph whose vertices are the elementary simplices together with
an extra vertex `v₀` for the outer face and whose edges are the doors -- shows that the
number of good elementary simplices has the same parity as the number of doors on the
boundary. -/
theorem card_goodCells_parity {n : ℕ} {S : Simplex ℝ (Pt n) n}
    (T : Triangulation (solid S)) (L : Pt n → Fin (n + 1)) (hL : IsSpernerLabelling T L) :
    (T.goodCells L).card % 2 = (T.boundaryDoors L).card % 2 := by
  sorry

/-!
## The general triangulation version

The counting argument above never uses that the triangulated region is a simplex, nor
that the labelling is a Sperner labelling: it only uses that an interior door is shared
by exactly two elementary simplices while a boundary door belongs to exactly one.  It
therefore holds for a triangulation of an arbitrary region -- an arbitrary finite
`n`-dimensional complex -- and in that generality it is what the applications to
regions that are not simplices (such as the square of Monsky's theorem) require.
-/

/-- **Sperner's lemma for an arbitrary triangulated region.** For any triangulation of
any region `R ⊆ ℝⁿ` and any labelling of the plane by `n + 1` colours, the number of
good elementary simplices has the same parity as the number of doors on the boundary of
`R`.  `card_goodCells_parity` is the special case `R = solid S`. -/
theorem card_goodCells_parity_general {n : ℕ} {R : Set (Pt n)} (T : Triangulation R)
    (L : Pt n → Fin (n + 1)) :
    (T.goodCells L).card % 2 = (T.boundaryDoors L).card % 2 := by
  sorry

/-- **Corollary.** If a triangulation of a region `R ⊆ ℝⁿ` has an odd number of doors on
the boundary of `R`, then it has an elementary simplex whose `n + 1` vertices carry the
`n + 1` different colours. -/
theorem exists_good_of_odd_boundaryDoors {n : ℕ} {R : Set (Pt n)} (T : Triangulation R)
    (L : Pt n → Fin (n + 1)) (h : Odd (T.boundaryDoors L).card) :
    ∃ i, T.IsGood L i := by
  sorry

/-!
## The subdivision induced on a straight boundary edge

The counting of the doors on the boundary of a plane region (Section 3.3, and Claim 2
in the proof of Monsky's theorem) uses one further geometric property of a
triangulation: the elementary triangles subdivide a straight piece `[a, b]` of the
boundary of the region into consecutive little segments
`[c₀, c₁], [c₁, c₂], …, [cₖ₋₁, cₖ]` with `c₀ = a` and `cₖ = b`, each of which is a facet of
exactly one elementary triangle.  Consequently the doors of the triangulation that lie
on `[a, b]` are exactly the pairs of consecutive `cᵢ`'s whose colours are `0` and `1`.

This is stated below as `exists_boundary_chain` and, like the statements of Sperner's
lemma itself, is left unproved here; everything else about the doors on a boundary edge
is derived from it (see `Monsky.odd_boundaryDoors_unitSquare`).
-/

/-- Two points form a *door pair* for a labelling `L` of the plane when they carry the
two colours `0` and `1` (in either order); a facet of an elementary triangle is a door
precisely when its two endpoints form a door pair. -/
def IsDoorPair (L : Pt 2 → Fin 3) (x y : Pt 2) : Prop :=
  (L x = 0 ∧ L y = 1) ∨ (L x = 1 ∧ L y = 0)

/-- **The subdivision induced on a straight boundary edge** (assumed, see above).  Let
`T` triangulate a plane region `R`, let `[a, b]` be a segment contained in the boundary
of `R`, and suppose that every door of `T` on the boundary of `R` lies on `[a, b]`.
Then `[a, b]` is subdivided by the triangulation into consecutive segments
`[c i, c (i+1)]`, `i < k`, with `c 0 = a` and `c k = b`, and the doors on the boundary
of `R` are exactly the consecutive pairs carrying the colours `0` and `1`. -/
theorem exists_boundary_chain {R : Set (Pt 2)} (T : Triangulation R) (L : Pt 2 → Fin 3)
    {a b : Pt 2} (hseg : segment ℝ a b ⊆ frontier R)
    (hall : ∀ p ∈ T.boundaryDoors L, facetSet (T.cells p.1) p.2 ⊆ segment ℝ a b) :
    ∃ (k : ℕ) (c : ℕ → Pt 2), c 0 = a ∧ c k = b ∧ (∀ i ≤ k, c i ∈ segment ℝ a b) ∧
      (T.boundaryDoors L).card =
        ((Finset.range k).filter fun i => IsDoorPair L (c i) (c (i + 1))).card := by
  sorry

end Sperner
