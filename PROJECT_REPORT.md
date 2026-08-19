# Formalization report: Monsky's theorem and Sperner's lemma

Final state of the project, as a human-readable account of **what is proved**, **what is
not**, **why the project is arranged the way it is**, and **what a follow-up project
would have to build**.

Sources followed:

* `monsky.pdf` — W. Sablan, *An Exposition of Monsky's Theorem* (Sections 1–4);
* `sperner.pdf` — S. Ruangwises, *Sperner's Lemma and Fair Division* (Sections 2–3).

Everything below refers to Lean 4 with Mathlib (toolchain and Mathlib revision pinned by
`lean-toolchain` / `lake-manifest.json`). The whole project compiles: `lake build`
succeeds with no errors, only `declaration uses 'sorry'` warnings for the statements
listed in §2.

---

## 1. Layout

| File | Role | Thms | Defs | `sorry` |
|---|---|---:|---:|---:|
| `RequestProject/PadicAbsoluteValue.lean` | Section 2 of Sablan: `v_p`, absolute values, `\|·\|_p` | 12 | 3 | 0 |
| `RequestProject/Chevalley.lean` | Chevalley extension theorem (the quoted input of Section 2) | 12 | 0 | 0 |
| `RequestProject/Sperner.lean` | Sections 2–3 of Ruangwises: simplices, triangulations, Sperner's lemma | 14 | 15 | **14** |
| `RequestProject/TriangleArea.lean` | Plane vocabulary; determinant area = Lebesgue measure; additivity | 15 | 8 | 0 |
| `RequestProject/Monsky.lean` | Section 4 of Sablan: the labelling, Lemma 4.2, Theorem 4.3 | 46 | 14 | 0 |
| `RequestProject/SimplexDissection.lean` | `n`-dimensional dissections; affine images of the standard simplex; refinement | 33 | 13 | 0 |
| `RequestProject/RegularPolygon.lean` | Regular `n`-gon, fan triangles, the trigonometry they need | 50 | 8 | 0 |
| `RequestProject/Generalizations.lean` | Theorem 4.5 (Mead), Theorem 4.6 (Kasimatis) | 19 | 3 | **2** |
| `RequestProject/Archive/Sperner.lean` | Superseded first draft (plane triangles, `ℝ × ℝ`) | 2 | 18 | 2 |
| `RequestProject/Main.lean` | Imports everything | — | — | — |

Import chain: `PadicAbsoluteValue` ← `Chevalley`; `Sperner` ← `TriangleArea` ←
`Monsky` ← `SimplexDissection`, `RegularPolygon` ← `Generalizations`; `Main` pulls in
all of them plus the archive.

---

## 2. What is proved

"Proved" below means: compiles, and `#print axioms` reports only `propext`,
`Classical.choice`, `Quot.sound`. Results whose axiom list also contains `sorryAx` are
listed separately in §3.

### 2.1 The p-adic absolute value (Sablan, Section 2) — complete

All of Section 2 is proved, including the input the paper quotes without proof.

* `Monsky.padicValuation`, `Monsky.padicValuation_eq_of_repr` — Definition 2.1: for
  `x = p^n·(a/b)` with `p ∤ a`, `p ∤ b`, the valuation is `n`. Auxiliary:
  `Monsky.padicValRat_zpow_self`.
* `Monsky.FieldAbsoluteValue`, `Monsky.fieldAbsoluteValue_axioms`,
  `Monsky.isNonarchimedean_iff` — Definition 2.2, the four axioms and condition (4′).
* `Monsky.absoluteValue_add_eq_of_lt` — Proposition 2.3: `|y| < |x| ⟹ |x+y| = |x|`.
* `Monsky.padicAbs`, `Monsky.padicAbs_eq_zpow`, `Monsky.padicAbs_isAbsoluteValue`,
  `Monsky.padicAbs_isNonarchimedean` — Definition 2.4.
* `Monsky.padicAbs_two_one`, `Monsky.padicAbs_two_two` — Example 2.5 (`|1|₂ = 1`,
  `|2|₂ = 1/2`).
* `Monsky.padicAbs_two_int_lt_one_iff` — Remark 2.6: for `n : ℤ`, `|n|₂ < 1 ↔ n` even.
* `Monsky.exists_extension_of_padicAbs` — **the Chevalley extension theorem**, which the
  paper only cites: there is a non-archimedean real-valued absolute value on `ℝ`
  restricting to `|·|_p` on `ℚ`.

`Chevalley.lean` proves the extension theorem in two forms. Mathlib has no result named
after Chevalley in valuation theory, but it does have the local-subring/domination
machinery (`LocalSubring.exists_le_valuationSubring`, `LocalSubring.isMax_iff`), so:

* **Krull form**, `ValuationSubring.exists_comap_eq`: for a field map `f : K →+* L` and a
  valuation subring `A ⊆ K` there is a valuation subring `B ⊆ L` with `B.comap f = A`.
* **Rank-one form for `ℚ ⊆ ℝ`**,
  `Chevalley.exists_nonarchimedean_absoluteValue_real_extending_padicNorm`. This is *not*
  a formal consequence of the Krull form (an extended Krull valuation need not have rank
  one), so it is proved separately: `ℝ`, as an abstract field of cardinality continuum,
  embeds into an algebraic closure of `ℚ_p` (via cardinality computations
  `Padic.cardinalMk_eq_continuum`, `PadicAlgCl.cardinalMk_eq_continuum`,
  `nonempty_ringHom_real_padicAlgCl`), and the p-adic norm is pulled back.

### 2.2 Plane geometry and areas — complete

`TriangleArea.lean`:

* `Monsky.Pt2`, `Monsky.pt`, `Monsky.PlaneTriangle`, `Monsky.det2`, `Monsky.area` — a
  triangle is a Mathlib `Affine.Simplex ℝ Pt2 2`; its area is `|det|/2`.
* `Monsky.volume_solid` — the determinant area of a triangle equals its Lebesgue
  measure. Proved by transporting the standard triangle `stdTri` along the affine map
  `triAff` and using the change-of-variables formula for linear maps.
* `Monsky.volume_eq_sum_of_triangulation` — the measure of a triangulated region is the
  sum of the measures of the cells (interiors disjoint, boundaries null). This is what
  makes "equidissection into `m` triangles" imply "each triangle has area `1/m`".
* Supporting: `convex_solid`, `isCompact_solid`, `measurableSet_solid`,
  `volume_interior_solid`.

### 2.3 Monsky's theorem (Sablan, Section 4) — proved, modulo the two assumed Sperner inputs

`Monsky.lean` contains no `sorry` of its own; every step of Section 4 is a real proof.
Its dependence on the two unproved Sperner statements is discussed in §3.

* `Monsky.P0`, `P1`, `P2`, `Monsky.label`, `Monsky.P_partition`,
  `label_eq_zero_iff` / `label_eq_one_iff` / `label_eq_two_iff` — Figure 4: the three
  sets partition the plane and are exactly the fibres of `label`.
* `Monsky.P1_add_P0`, `Monsky.P2_add_P0` — **Proposition 4.1** (translation stability of
  the labelling). *Axiom-clean.*
* `Monsky.one_lt_v_det2`, `Monsky.one_lt_abs_area_of_isComplete` — **Lemma 4.2**: a
  complete ("good") triangle has area of 2-adic absolute value `> 1`. *Axiom-clean.*
* The unit square `Monsky.unitSquare` and its topology:
  `isSquareRegion_unitSquare`, `unitSquare_eq_pi`, `isClosed_unitSquare`,
  `interior_unitSquare`, `mem_unitSquare_iff`, `mem_frontier_unitSquare_iff`,
  `volume_unitSquare`.
* The three claims of the proof:
  * `Monsky.label_unitSquare_corners` — the corner labels of Figure 5. *Axiom-clean.*
  * `Monsky.completeEdge_subset_bottomEdge` — every complete boundary edge lies on the
    bottom edge from `(0,0)` to `(1,0)`. *Axiom-clean.*
  * `Monsky.odd_boundaryDoors_unitSquare` — the number of complete boundary edges is
    odd. Derived from the assumed boundary-subdivision statement plus the purely
    combinatorial `Monsky.card_changes_parity` (a `Bool`-valued sequence changes value
    an odd number of times iff its endpoints differ).
* `Monsky.monsky_unitSquare` — Monsky's theorem for the unit square.
* Transport to an arbitrary square: `Monsky.mapTriangulation` (pushing a triangulation
  along an injective affine map), the explicit maps `sqAff`/`sqAffInv` with
  `sqAffInv_sqAff`, `sqAff_sqAffInv`, `det2_sqAffInv`, `area_map_sqAffInv`,
  `sqAffInv_image_square`.
* **Theorem 1.1 = Theorem 4.3**, `Monsky.monsky`: for any square region `S` in the plane
  and any triangulation of `S` into `m` triangles of equal area, `m` is even; and the
  restatement `Monsky.monsky'`: for odd `m` no such triangulation exists.

### 2.4 The generalizations — construction halves proved

`SimplexDissection.lean` (axiom-clean throughout) builds the `n`-dimensional vocabulary:

* `Monsky.SimplexDissection n R` — finitely many nondegenerate `n`-simplices covering
  `R` with pairwise disjoint interiors; `Monsky.SimplexDissection.IsEqui` — all cells of
  equal Lebesgue measure.
* Affine images of the standard simplex: `affPt`, `affPoints`, `affSimplex`, `deltaSet`,
  with `affineIndependent_affPoints`, `solid_affSimplex`, `volume_solid_affSimplex`
  (`= |det M|/n!`), `image_interior_affPt`, `solid_eq_affSimplex`.
* `Monsky.SimplexDissection.exists_of_mul` — **the refinement lemma**: an equidissection
  into `m` cells refines to one into `m·k`, by slicing the standard simplex into `k`
  equal-volume pieces along the first coordinate (`splitMatrix`, `deltaPiece`,
  `iUnion_deltaPiece`, `interior_deltaPiece_disjoint`).

`RegularPolygon.lean` (axiom-clean throughout): `Monsky.ngonVertex`,
`Monsky.regularNGon` (convex hull of the `n` vertices on the unit circle),
`Monsky.fanSimplex`, polar coordinates (`exists_polar`), the vertex-sum identity
`sum_ngonVertex` (hence `zero_mem_regularNGon`), the half-plane containment
`regularNGon_subset_halfplane`, the covering `iUnion_solid_fanSimplex`, and the
strict-sector disjointness `interior_fanSimplex_disjoint`.

`Generalizations.lean`:

* **Theorem 4.5 (Mead), construction direction.** `Monsky.kuhnMatrix`,
  `Monsky.kuhnRegion` and Kuhn's triangulation: `abs_det_kuhnMatrix`,
  `det_kuhnMatrix_ne_zero`, `solid_kuhn`, `iUnion_kuhnRegion`,
  `interior_kuhnRegion_disjoint`, giving
  `Monsky.exists_equidissection_unitCube_factorial` (the cube `[0,1]ⁿ` splits into `n!`
  simplices of equal volume) and, with the refinement lemma,
  `Monsky.exists_equidissection_unitCube` (into `m` whenever `n! ∣ m`).
* **Theorem 4.6 (Kasimatis), construction direction.** `Monsky.iUnion_ngonFan`,
  `Monsky.exists_equidissection_regularNGon_n` (the fan from the centre is an
  equidissection into `n` triangles) and `Monsky.exists_equidissection_regularNGon`
  (into `m` whenever `n ∣ m`). These hold for every `n ≥ 3`, not only `n ≥ 5`.

---

## 3. What is *not* proved

18 declarations are stated but unproved. They fall into three groups.

### 3.1 Sperner's lemma itself — `RequestProject/Sperner.lean` (14 `sorry`s)

This file is still the statement-only skeleton produced under the original instruction
("don't attempt to prove any of the statements"), and it was never revisited. Unproved:

| Declaration | Paper reference |
|---|---|
| `Sperner.card_vertexSet` | Def. 2.3 (a `k`-simplex has `k+1` vertices) |
| `Sperner.sperner`, `Sperner.exists_good` | Lemma 2.5 / Corollary 2.6 (general `n`) |
| `Sperner.sperner_two`, `Sperner.exists_good_two` | Lemma 2.1 / Corollary 2.2 (triangle) |
| `Sperner.sperner_one` | §3.1, one-dimensional base case |
| `Sperner.card_doors_le_two` | §3.3, a cell has at most two doors |
| `Sperner.isGood_iff_card_doors_eq_one` | §3.3, good ⟺ exactly one door |
| `Sperner.boundaryDoor_subset_facetSet` | §3.3, boundary doors lie on one facet |
| `Sperner.odd_card_boundaryDoors` | §3.3, odd number of boundary doors |
| `Sperner.card_goodCells_parity` | §3.3, the parity count (simplex case) |
| `Sperner.card_goodCells_parity_general` | the same for an arbitrary triangulated region |
| `Sperner.exists_good_of_odd_boundaryDoors` | corollary used by Monsky |
| `Sperner.exists_boundary_chain` | the subdivision induced on a straight boundary edge |

**Only two of these are actually used** by the rest of the project:
`Sperner.exists_good_of_odd_boundaryDoors` and `Sperner.exists_boundary_chain`. The other
twelve are pure skeleton: deleting them would not affect any other file.

`exists_boundary_chain` is not in either paper — it is the geometric fact the papers use
silently, that the cells of a triangulation cut a straight boundary segment `[a,b]` into
consecutive sub-segments `[c₀,c₁],…,[c_{k-1},c_k]`, so that the boundary doors are
exactly the consecutive colour changes. It had to be isolated because the informal
"count the dots along the bottom edge" argument depends on it.

**Consequence.** `#print axioms` for `Monsky.monsky`, `Monsky.monsky'`,
`Monsky.monsky_unitSquare` and `Monsky.odd_boundaryDoors_unitSquare` reports
`sorryAx` in addition to the standard three. Monsky's theorem is therefore proved
*conditionally on Sperner's lemma and on the boundary-subdivision statement*, which is
exactly the status the user sanctioned ("Sperner's lemma may be assumed"). Nothing else
is assumed: Lemma 4.2, Proposition 4.1, the corner labels, the complete-edge
localization, the area theory, Chevalley's theorem and both construction directions of
§2.4 are all axiom-clean.

Note that no `axiom` declarations were introduced anywhere: the assumptions are kept as
ordinary `theorem`s with `sorry`, so that `#print axioms` reports them honestly.

### 3.2 The deep halves of Mead and Kasimatis — `Generalizations.lean` (2 `sorry`s)

* `Monsky.factorial_dvd_of_equidissection_unitCube`: an equidissection of `[0,1]ⁿ` into
  `m > 0` simplices forces `n! ∣ m`.
* `Monsky.dvd_of_equidissection_regularNGon`: for `n ≥ 5`, an equidissection of the
  regular `n`-gon into `m > 0` triangles forces `n ∣ m`.

Both rest on Monsky-style p-adic/Sperner arguments (in `n` dimensions for Mead; with
several primes and a nontrivial valuation-theoretic case analysis for Kasimatis). The
two full equivalences `Monsky.mead` and `Monsky.kasimatis` are assembled from the two
halves and therefore also carry `sorryAx`.

### 3.3 The archive — `RequestProject/Archive/Sperner.lean` (2 `sorry`s)

A superseded first draft in which the plane is `ℝ × ℝ` and a triangle is a bare triple of
points (`Archive.Sperner.Triangle`, `Dissection`, `Triangulation`, `IsCompleteEdge`,
`IsCompleteTriangle`, and Lemma 3.3 as `Archive.Sperner.sperner`). It is kept for the
record, is imported only by `Main.lean`, and nothing depends on it. It can be deleted
without consequence.

---

## 4. Design choices

1. **Simplices, not ad-hoc triangles.** A cell is `Affine.Simplex ℝ (Fin n → ℝ) n`, i.e.
   `n+1` affinely independent points. This gives nondegeneracy for free, gives faces and
   facets from Mathlib, and makes the plane case (`n = 2`) literally an instance of the
   general case. The first draft used a `Triangle` structure of three points with a
   separate nondegeneracy predicate; it was abandoned (see §3.3) because every geometric
   lemma had to be reproved by hand.

2. **`Pt n := Fin n → ℝ` rather than `EuclideanSpace`.** Coordinates are needed
   constantly (the labelling reads off `q 0` and `q 1`; Kuhn's triangulation is defined
   by inequalities on coordinates), and the Lebesgue measure on `Fin n → ℝ` is the
   product measure with the change-of-variables lemma available. The Euclidean norm plays
   no role in either paper.

3. **Triangulations of an arbitrary region, not only of a simplex.** `Triangulation R`
   takes an arbitrary `R ⊆ ℝⁿ` (finite face-to-face family of `n`-cells covering `R`,
   interiors pairwise disjoint). The papers state Sperner's lemma for a simplex, but
   Monsky's theorem needs it for a *square*, so the door-counting step is stated at the
   general level (`card_goodCells_parity_general`) with the simplex version as the
   special case. This is the single most important structural deviation from the sources,
   and it is what allowed Section 4 to be proved without re-deriving anything.

4. **Two dissection notions, deliberately.** `Sperner.Triangulation` is *face-to-face*
   (needed for the door count); `Monsky.SimplexDissection` is not (Definition 3.1 of the
   paper only asks for a cover with disjoint interiors, and the fan of a polygon and the
   refinements of §2.4 are naturally stated that way). Theorem 4.3 is stated for a
   `Triangulation`, Theorems 4.5/4.6 for a `SimplexDissection`, matching the sources.

5. **"Equal area" is Lebesgue measure.** `IsEqui` compares `volume (solid …)`. In the
   plane this coincides with the determinant formula by `Monsky.volume_solid`, so the
   two-dimensional statements really are the paper's. Working with measure rather than
   determinants is what makes the `n`-dimensional statements and the refinement lemma
   uniform.

6. **The p-adic valuation is `ℤ`-valued.** The value `∞` at `0` of Definition 2.1 is
   never used: everything is mediated through the absolute value, which is `0` at `0`.
   This is recorded in the docstring of `Monsky.padicValuation`.

7. **The labelling is a function on all of `ℝ²`.** `Monsky.label v : Pt2 → Fin 3` is
   total, defined from an arbitrary non-archimedean absolute value `v` on `ℝ`, rather
   than a labelling of the vertices of a given triangulation. This removes all
   well-definedness side conditions and makes Proposition 4.1 a statement about the
   plane, as in the paper.

8. **Chevalley's theorem proved, not assumed.** The paper cites it; here it is a theorem.
   The rank-one statement needed is genuinely stronger than the Krull extension theorem,
   hence the separate cardinality-based proof (§2.1).

9. **Squares are handled by transport, not by symmetry.** Rather than redoing the
   argument for a general square, an explicit affine isomorphism carries any square to
   the unit square and a triangulation along with it (`mapTriangulation`), with the
   area-scaling lemmas proved by hand. This keeps the core proof entirely concrete.

10. **Hypotheses were pruned.** In three lemmas of `Monsky.lean` the hypothesis that the
    absolute value extends the 2-adic one turned out to be unnecessary and was dropped;
    the docstrings say so. `exists_equidissection_regularNGon` is proved for `n ≥ 3`
    although Theorem 4.6 only asks for `n ≥ 5`.

---

## 5. What a follow-up project would need

Roughly in dependency order. Items (A) and (B) are what upgrade Monsky's theorem from
conditional to unconditional; (C) and (D) are new mathematics relative to the sources.

### A. Sperner's lemma, in the generality already stated (the main gap)

Target: remove the `sorry` from `Sperner.card_goodCells_parity_general` and hence from
`Sperner.exists_good_of_odd_boundaryDoors`. Suggested route, all of it inside the
existing vocabulary:

1. **Facet identification.** The missing workhorse is a lemma saying that in a
   face-to-face triangulation, an *interior* facet of a cell is a facet of exactly one
   other cell, and a facet contained in `frontier R` is a facet of exactly one cell.
   Everything else in the counting argument is bookkeeping. This needs: `facetSet` is a
   `(n-1)`-dimensional convex set with nonempty relative interior; a point of the
   relative interior of a facet has a neighbourhood meeting at most two cells; and the
   face-to-face condition upgrades "two cells share an `(n-1)`-set" to "they share a
   facet". This is the real work — Mathlib has no theory of simplicial complexes in
   `ℝⁿ` with this content.
2. **Double counting.** With (1), `card_goodCells_parity_general` follows by counting
   the pairs `(cell, door of it)` in two ways, using the already-stated
   `card_doors_le_two` and `isGood_iff_card_doors_eq_one` — both of which are pure
   `Finset`/`Fin` combinatorics about the map `j ↦ L (c.points j)` and should be short
   once attempted.
3. **The induction** (`sperner_one` → `odd_card_boundaryDoors` → `sperner`) is only
   needed for the simplex statements of Section 2, which nothing else in the project
   uses. It requires the extra step that the triangulation of a simplex induces a
   triangulation of a facet — a genuine piece of work, and separable from (1)–(2).

### B. The boundary-subdivision statement

`Sperner.exists_boundary_chain`: cells of a triangulation cut a straight boundary segment
`[a,b]` into consecutive sub-segments. Proof sketch: the facets contained in `[a,b]` are
sub-segments with pairwise disjoint interiors whose union is `[a,b]`; order their
endpoints by the affine coordinate along `[a,b]` and induct. Needs a "finitely many
closed intervals with disjoint interiors covering an interval are consecutive" lemma,
which is not in Mathlib in usable form. Independent of (A).

### C. Mead's theorem, hard direction

`factorial_dvd_of_equidissection_unitCube`. Needs, on top of (A) in dimension `n`:
* the `n`-dimensional analogue of the labelling — for each prime `p` and each of the
  `n` coordinates, a colour class defined by comparing `|x_i|_p`, giving an
  `(n+1)`-colouring of `ℝⁿ` stable under translation by "small" vectors;
* the analogue of Lemma 4.2: a rainbow cell has `|det| > 1` p-adically;
* the counting: a full simplicial-complex Sperner argument for the cube, run for each
  prime `p ≤ n`, followed by an arithmetic argument assembling `n! ∣ m` from the
  individual `p`-adic valuations of `m`.
This is a substantially larger project than Monsky's theorem itself.

### D. Kasimatis' theorem, hard direction

`dvd_of_equidissection_regularNGon`. Beyond (A): a theory of the field
`ℚ(ζ_n)` / the cyclotomic coordinates of the polygon's vertices, several extensions of
the p-adic absolute value chosen to separate the vertices, and the case analysis on
`n` (the reason the statement asks for `n ≥ 5`). Should be attempted only after (C).

### E. Nice-to-have cleanups

* Delete `RequestProject/Archive/` and its import in `Main.lean` — it is dead code with
  two `sorry`s that inflate the count.
* If the fair-division applications of `sperner.pdf` (Sections 4–5: envy-free rent
  division) are wanted, they follow from `Sperner.exists_good` plus a compactness
  argument; nothing of them is present here.
* `Sperner.card_vertexSet` (a `k`-simplex has `k+1` vertices) is a one-line consequence
  of injectivity of the points of an affinely independent family and is only unproved
  because the file was never revisited.

---

## 6. One-line status

Section 2 of the paper is completely proved, including the Chevalley input it only
cites; Section 4 (Monsky's theorem, in the paper's full generality for an arbitrary
square) is completely proved *given* Sperner's lemma and one boundary-subdivision fact,
both of which remain stated-but-unproved in `Sperner.lean`; of the two quoted
generalizations, the construction directions are proved and the divisibility directions
are not.
