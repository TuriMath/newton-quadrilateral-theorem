import Mathlib

/-!
# Newton's theorem (quadrilateral): statement A (Noether)

Source (issue TuriMath/newton-quadrilateral-theorem#1, quoting Wikipedia,
"Newton's theorem (quadrilateral)", §Statement; Alsina–Nelsen, *Charming Proofs*):

> Let ABCD be a tangential quadrilateral with at most one pair of parallel sides.
> Furthermore, let E and F the midpoints of its diagonals AC and BD and P be the center
> of its incircle. Given such a configuration the point P is located on the Newton line,
> that is line EF connecting the midpoints of the diagonals.
-/

namespace TuriMath.NewtonQuadrilateralTheorem.A

open EuclideanGeometry
open scoped Affine RealInnerProductSpace

/-- **Newton's theorem (quadrilateral).**

Mapping from the source quote to the Lean, one line each:
* "the Euclidean plane" (issue notes) ↦ points of `EuclideanSpace ℝ (Fin 2)`, i.e. ℝ² with the
  Euclidean metric; Mathlib's standard concrete plane.
* "ABCD be a … quadrilateral" (convex, vertices in order A, B, C, D; issue notes) ↦
  `¬ Collinear ℝ {A, B, C, D}` and `∃ X, Sbtw ℝ A X C ∧ Sbtw ℝ B X D`: the open diagonals
  AC and BD cross. Together these say exactly that ABCD is a (non-degenerate) convex
  quadrilateral with sides AB, BC, CD, DA (crossing diagonals + not all on one line forces
  no three vertices collinear).
* "tangential … its incircle", centre "P" ↦ a sphere (circle) `s` with `0 < s.radius`
  and, for each side XY ∈ {AB, BC, CD, DA}, a point `T ∈ segment ℝ X Y` at which the line
  `line[ℝ, X, Y]` is tangent to `s` (`Sphere.IsTangentAt`). Tangency is to the side
  *segments*, as the issue notes require. P is `s.center`. "Inside the quadrilateral" is
  not added separately: a circle touching all four side segments of a convex quadrilateral
  lies inside it (it lies in the closed half-plane of each side line containing the
  opposite side's touching point, which is inside the quadrilateral), so it is implied.
* "with at most one pair of parallel sides" ↦
  `¬ (line[ℝ, A, B] ∥ line[ℝ, C, D] ∧ line[ℝ, B, C] ∥ line[ℝ, D, A])`
  (`AffineSubspace.Parallel` of the side lines).
* "E and F the midpoints of its diagonals AC and BD" ↦ `midpoint ℝ A C`, `midpoint ℝ B D`.
* "P is located on … line EF" ↦
  `s.center ∈ line[ℝ, midpoint ℝ A C, midpoint ℝ B D]`.
The circle is universally quantified: "the centre of its incircle" for any incircle `s`
(the hypotheses say `s` is one). -/
def Statement : Prop :=
  ∀ (A B C D : EuclideanSpace ℝ (Fin 2)) (s : Sphere (EuclideanSpace ℝ (Fin 2))),
    ¬ Collinear ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) →
    (∃ X, Sbtw ℝ A X C ∧ Sbtw ℝ B X D) →
    0 < s.radius →
    (∃ T ∈ segment ℝ A B, s.IsTangentAt T line[ℝ, A, B]) →
    (∃ T ∈ segment ℝ B C, s.IsTangentAt T line[ℝ, B, C]) →
    (∃ T ∈ segment ℝ C D, s.IsTangentAt T line[ℝ, C, D]) →
    (∃ T ∈ segment ℝ D A, s.IsTangentAt T line[ℝ, D, A]) →
    ¬ (line[ℝ, A, B] ∥ line[ℝ, C, D] ∧ line[ℝ, B, C] ∥ line[ℝ, D, A]) →
    s.center ∈ line[ℝ, midpoint ℝ A C, midpoint ℝ B D]

/-! ## Sanity section

All hypotheses hold at once for the tangential isosceles trapezoid
A = (-2, -1), B = (2, -1), C = (1/2, 1), D = (-1/2, 1) with incircle the unit circle at the
origin (touching points (0, -1), (4/5, 3/5), (0, 1), (-4/5, 3/5); diagonals cross at
(0, 3/5); AB ∥ CD but BC ∦ DA). -/

namespace Sanity

private abbrev Pl := EuclideanSpace ℝ (Fin 2)

private lemma inner2 (x y : Pl) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma dist2 (x y : Pl) : dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma tangent_of (A B c : Pl) (r t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hr : dist (AffineMap.lineMap A B t) c = r)
    (h1 : ⟪A - AffineMap.lineMap A B t, AffineMap.lineMap A B t - c⟫ = 0)
    (h2 : ⟪B - AffineMap.lineMap A B t, AffineMap.lineMap A B t - c⟫ = 0) :
    ∃ T ∈ segment ℝ A B, (⟨c, r⟩ : Sphere Pl).IsTangentAt T line[ℝ, A, B] := by
  refine ⟨AffineMap.lineMap A B t, ?_, ?_, ?_, ?_⟩
  · rw [segment_eq_image_lineMap]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
  · simpa [EuclideanGeometry.mem_sphere] using hr
  · exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · rw [affineSpan_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [SetLike.mem_coe, Sphere.mem_orthRadius_iff_inner_left]
    rcases hx with rfl | rfl <;> simpa using ‹_›

private noncomputable def pA : Pl := !₂[-2, -1]
private noncomputable def pB : Pl := !₂[2, -1]
private noncomputable def pC : Pl := !₂[1/2, 1]
private noncomputable def pD : Pl := !₂[-1/2, 1]
private noncomputable def pX : Pl := !₂[0, 3/5]
private noncomputable def s0 : Sphere Pl := ⟨0, 1⟩

/-- The hypotheses of `Statement` are simultaneously satisfiable. -/
example :
    ¬ Collinear ℝ ({pA, pB, pC, pD} : Set Pl) ∧
    (∃ X, Sbtw ℝ pA X pC ∧ Sbtw ℝ pB X pD) ∧
    0 < s0.radius ∧
    (∃ T ∈ segment ℝ pA pB, s0.IsTangentAt T line[ℝ, pA, pB]) ∧
    (∃ T ∈ segment ℝ pB pC, s0.IsTangentAt T line[ℝ, pB, pC]) ∧
    (∃ T ∈ segment ℝ pC pD, s0.IsTangentAt T line[ℝ, pC, pD]) ∧
    (∃ T ∈ segment ℝ pD pA, s0.IsTangentAt T line[ℝ, pD, pA]) ∧
    ¬ (line[ℝ, pA, pB] ∥ line[ℝ, pC, pD] ∧ line[ℝ, pB, pC] ∥ line[ℝ, pD, pA]) := by
  refine ⟨?_, ⟨pX, ?_, ?_⟩, by simp [s0], ?_, ?_, ?_, ?_, ?_⟩
  · -- C would lie on line AB, but C has y = 1 and line AB is y = -1.
    intro h
    have hC : pC ∈ line[ℝ, pA, pB] :=
      Collinear.mem_affineSpan_of_mem_of_ne h (by simp) (by simp) (by simp)
        (fun hAB => by have := congrArg (· 0) hAB; simp [pA, pB] at this; norm_num at this)
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hC
    have := congrArg (· 1) hr
    simp [pA, pB, pC, AffineMap.lineMap_apply_module] at this
    linarith
  · refine ⟨⟨4/5, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [pA, pC, pX, AffineMap.lineMap_apply_module] <;> norm_num
    · intro h; have := congrArg (· 0) h; simp [pA, pX] at this
    · intro h; have := congrArg (· 0) h; simp [pC, pX] at this
  · refine ⟨⟨4/5, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [pB, pD, pX, AffineMap.lineMap_apply_module] <;> norm_num
    · intro h; have := congrArg (· 0) h; simp [pB, pX] at this
    · intro h; have := congrArg (· 0) h; simp [pD, pX] at this; norm_num at this
  · apply tangent_of pA pB 0 1 (1/2) (by norm_num) (by norm_num)
    · rw [dist2]; simp [pA, pB, AffineMap.lineMap_apply_module]; norm_num
    · rw [inner2]; simp [pA, pB, AffineMap.lineMap_apply_module]; norm_num
    · rw [inner2]; simp [pA, pB, AffineMap.lineMap_apply_module]; norm_num
  · apply tangent_of pB pC 0 1 (4/5) (by norm_num) (by norm_num)
    · rw [dist2]; simp [pB, pC, AffineMap.lineMap_apply_module]; norm_num
    · rw [inner2]; simp [pB, pC, AffineMap.lineMap_apply_module]; norm_num
    · rw [inner2]; simp [pB, pC, AffineMap.lineMap_apply_module]; norm_num
  · apply tangent_of pC pD 0 1 (1/2) (by norm_num) (by norm_num)
    · rw [dist2]; simp [pC, pD, AffineMap.lineMap_apply_module]; norm_num
    · rw [inner2]; simp [pC, pD, AffineMap.lineMap_apply_module]; norm_num
    · rw [inner2]; simp [pC, pD, AffineMap.lineMap_apply_module]; norm_num
  · apply tangent_of pD pA 0 1 (1/5) (by norm_num) (by norm_num)
    · rw [dist2]; simp [pD, pA, AffineMap.lineMap_apply_module]; norm_num
    · rw [inner2]; simp [pD, pA, AffineMap.lineMap_apply_module]; norm_num
    · rw [inner2]; simp [pD, pA, AffineMap.lineMap_apply_module]; norm_num
  · -- BC ∦ DA: C - B = (-3/2, 2) is not a multiple of D - A = (3/2, 2).
    rintro ⟨-, h⟩
    have hd := h.direction_eq
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair] at hd
    have hmem : pB -ᵥ pC ∈ ℝ ∙ (pD -ᵥ pA) := hd ▸ Submodule.mem_span_singleton_self _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
    have h0 := congrArg (· 0) ha
    have h1 := congrArg (· 1) ha
    simp [pA, pB, pC, pD] at h0 h1
    norm_num at h0 h1
    linarith

end Sanity

end TuriMath.NewtonQuadrilateralTheorem.A
