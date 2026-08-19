import RequestProject.PadicAbsoluteValue

/-!
# Section 3: Dissections, triangulations and Sperner's lemma

This file formalises the statements of Section 3 of the paper
*An Exposition of Monsky's Theorem* (W. Sablan):

* Definition 3.1 -- dissections and equidissections of a plane region;
* Definition 3.2 -- triangulations (dissections meeting edge-to-edge);
* the labelling vocabulary: complete edges and complete triangles;
* Lemma 3.3 -- Sperner's lemma: the number of complete triangles and the number of
  complete edges on the boundary have the same parity.

No proofs are given: every statement is left as `sorry`.
-/

namespace Monsky

open scoped Classical

/-- A point of the plane. -/
abbrev Pt := ℝ × ℝ

/-- A triangle in the plane, given by its three vertices. -/
structure Triangle where
  a : Pt
  b : Pt
  c : Pt

namespace Triangle

/-- The set of vertices of a triangle. -/
def verts (T : Triangle) : Set Pt := {T.a, T.b, T.c}

/-- The (closed, solid) triangle: the convex hull of its three vertices. -/
def toSet (T : Triangle) : Set Pt := convexHull ℝ T.verts

/-- The area of a triangle, computed from the determinant formula
`area T = |det (b - a, c - a)| / 2`. -/
noncomputable def area (T : Triangle) : ℝ :=
  |(T.b.1 - T.a.1) * (T.c.2 - T.a.2) - (T.c.1 - T.a.1) * (T.b.2 - T.a.2)| / 2

/-- A triangle is nondegenerate when its three vertices are not collinear, equivalently
when its area is nonzero. -/
def Nondegenerate (T : Triangle) : Prop := T.area ≠ 0

/-- The three (unordered) edges of a triangle. -/
def edges (T : Triangle) : Set (Sym2 Pt) := {s(T.a, T.b), s(T.b, T.c), s(T.a, T.c)}

end Triangle

/-- The segment in the plane spanned by an unordered pair of points. -/
def edgeSegment (e : Sym2 Pt) : Set Pt :=
  Sym2.lift ⟨fun x y => segment ℝ x y, fun x y => segment_symm ℝ x y⟩ e

/-!
## Definition 3.1 (dissections and equidissections)
-/

/-- **Definition 3.1.** A dissection of a region `R` of the plane: a finite collection of
nondegenerate triangles whose union is `R` and whose interiors are pairwise disjoint.
The triangles are indexed by `Fin m`, so that `m` is the number of triangles. -/
structure Dissection (R : Set Pt) where
  /-- The number of triangles of the dissection. -/
  m : ℕ
  /-- The triangles of the dissection. -/
  T : Fin m → Triangle
  /-- Every triangle of the dissection is nondegenerate. -/
  nondegenerate : ∀ i, (T i).Nondegenerate
  /-- The triangles cover `R`. -/
  union_eq : (⋃ i, (T i).toSet) = R
  /-- The interiors of two distinct triangles are disjoint. -/
  interiors_disjoint :
    ∀ i j, i ≠ j → interior ((T i).toSet) ∩ interior ((T j).toSet) = ∅

namespace Dissection

variable {R : Set Pt}

/-- **Definition 3.1.** A dissection is an *equidissection* when all of its triangles
have the same area. -/
def IsEqui (D : Dissection R) : Prop := ∀ i j, (D.T i).area = (D.T j).area

/-- The set of all edges occurring in a dissection. -/
def edgeSet (D : Dissection R) : Set (Sym2 Pt) := ⋃ i, (D.T i).edges

/-- The set of all vertices occurring in a dissection. -/
def vertexSet (D : Dissection R) : Set Pt := ⋃ i, (D.T i).verts

/-- The edges of a dissection that lie on the boundary of `R`. -/
def boundaryEdgeSet (D : Dissection R) : Set (Sym2 Pt) :=
  {e ∈ D.edgeSet | edgeSegment e ⊆ frontier R}

end Dissection

/-!
## Definition 3.2 (triangulations)

A triangulation is a dissection whose triangles meet edge-to-edge: two distinct
triangles are either disjoint, or meet in a common vertex, or meet in a common edge.
This is what it means for the dissecting triangles to be cut out by a set of vertices
"connected to partition `R` into triangles".
-/

/-- **Definition 3.2.** A triangulation of a region `R` of the plane. -/
structure Triangulation (R : Set Pt) extends Dissection R where
  /-- Two distinct triangles are disjoint, meet in a common vertex, or meet in a
  common edge. -/
  meet_properly : ∀ i j, i ≠ j →
    (T i).toSet ∩ (T j).toSet = ∅ ∨
    (∃ x ∈ (T i).verts, x ∈ (T j).verts ∧ (T i).toSet ∩ (T j).toSet = {x}) ∨
    (∃ e ∈ (T i).edges, e ∈ (T j).edges ∧
      (T i).toSet ∩ (T j).toSet = edgeSegment e)

/-!
## Labellings, complete edges and complete triangles

Each vertex of a triangulation is labelled by one of `P₀, P₁, P₂`, i.e. by an element
of `Fin 3`.
-/

/-- A *complete edge* is an edge whose two endpoints are labelled `P₀` and `P₁`. -/
def IsCompleteEdge (L : Pt → Fin 3) (e : Sym2 Pt) : Prop :=
  ∃ x y : Pt, e = s(x, y) ∧ L x = 0 ∧ L y = 1

/-- A *complete triangle* is a triangle whose three vertices carry the three labels
`P₀, P₁, P₂` in some order. -/
def IsCompleteTriangle (L : Pt → Fin 3) (T : Triangle) : Prop :=
  ({L T.a, L T.b, L T.c} : Set (Fin 3)) = Set.univ

namespace Dissection

variable {R : Set Pt}

/-- The set of indices of complete triangles of a dissection. -/
def completeTriangles (D : Dissection R) (L : Pt → Fin 3) : Set (Fin D.m) :=
  {i | IsCompleteTriangle L (D.T i)}

/-- The set of complete edges lying on the boundary of `R`. -/
def boundaryCompleteEdges (D : Dissection R) (L : Pt → Fin 3) : Set (Sym2 Pt) :=
  {e ∈ D.boundaryEdgeSet | IsCompleteEdge L e}

end Dissection

/-- **Lemma 3.3 (Sperner).** For a triangulation of a plane region `R` whose vertices are
labelled by `P₀`, `P₁` or `P₂`, the number of complete triangles and the number of
complete edges on the boundary of `R` have the same parity.  (The hypothesis that `R` is
a polygon is carried by the existence of the triangulation `t`.) -/
theorem sperner {R : Set Pt} (t : Triangulation R) (L : Pt → Fin 3) :
    (t.toDissection.completeTriangles L).ncard % 2 =
      (t.toDissection.boundaryCompleteEdges L).ncard % 2 := by
  sorry

/-- **Lemma 3.3, corollary.** If the number of complete edges on the boundary is odd,
then the triangulation contains at least one complete triangle. -/
theorem exists_completeTriangle_of_odd_boundary {R : Set Pt} (t : Triangulation R)
    (L : Pt → Fin 3) (h : Odd (t.toDissection.boundaryCompleteEdges L).ncard) :
    ∃ i, IsCompleteTriangle L (t.T i) := by
  sorry

end Monsky
