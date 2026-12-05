import Mathlib

/-!
# Newton's theorem (quadrilateral): statement B (Gauss, blind)

Source (Wikipedia, "Newton's theorem (quadrilateral)", §Statement; Alsina–Nelsen,
*Charming Proofs*, pp. 117–118):
> Let ABCD be a tangential quadrilateral with at most one pair of parallel sides.
> Furthermore, let E and F the midpoints of its diagonals AC and BD and P be the
> center of its incircle. Given such a configuration the point P is located on the
> Newton line, that is line EF connecting the midpoints of the diagonals.

This version is deliberately elementary: points are coordinate pairs in `ℝ × ℝ`, and every
metric notion is written out with explicit coordinate formulas (so the sup norm on `ℝ × ℝ`
never enters). `cross u v = u₁v₂ − u₂v₁` is the 2D cross product, and `orient X Y Z` is
twice the signed area of triangle XYZ.

## Mapping from the source to the Lean
* "the Euclidean plane"                → points `A B C D P : ℝ × ℝ`, explicit dot/cross products.
* "ABCD is a (convex) quadrilateral"   → `IsConvexQuad A B C D`: the four consecutive turns
  `orient A B C`, `orient B C D`, `orient C D A`, `orient D A B` are all `> 0` or all `< 0`
  (a strictly convex quadrilateral with vertices in this cyclic order; sides AB, BC, CD, DA).
* "P is the center of its incircle, a circle inside the quadrilateral" → `0 < r`, and
  `InsideSide P X Y Z`: P is strictly on the same side of each side line XY as the next vertex Z.
* "the incircle is tangent to all four sides (the side segments)" → `TouchesSide P r X Y`
  for each side: some point `T = X + t(Y − X)` with `t ∈ [0,1]` (on the closed segment)
  has `(T − P) · (Y − X) = 0` (radius ⊥ side) and `|T − P|² = r²`. Together with P being on
  the inner side, the closed disk of radius r about P lies in the quadrilateral.
* "at most one pair of parallel sides" → `¬ (Par A B C D ∧ Par B C D A)`, where
  `Par X Y Z W` means `cross (Y − X) (W − Z) = 0`, i.e. XY ∥ ZW.
* "E, F midpoints of diagonals AC, BD" → `E = ((A₁+C₁)/2, (A₂+C₂)/2)`, `F` likewise for B, D.
* "P lies on line EF"                  → `cross (F − E) (P − E) = 0` (P, E, F collinear;
  E ≠ F under the parallel hypothesis, so this is exactly "P ∈ line EF").
-/

namespace TuriMath.NewtonQuadrilateralTheorem.B

/-- 2D cross product of the vectors `u` and `v`. -/
def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Twice the signed area of triangle `XYZ` (positive iff X, Y, Z turn counterclockwise). -/
def orient (X Y Z : ℝ × ℝ) : ℝ := cross (Y - X) (Z - X)

/-- `ABCD` (vertices in this cyclic order) is a strictly convex quadrilateral. -/
def IsConvexQuad (A B C D : ℝ × ℝ) : Prop :=
  (0 < orient A B C ∧ 0 < orient B C D ∧ 0 < orient C D A ∧ 0 < orient D A B) ∨
  (orient A B C < 0 ∧ orient B C D < 0 ∧ orient C D A < 0 ∧ orient D A B < 0)

/-- `P` lies strictly on the same side of line `XY` as `Z`. -/
def InsideSide (P X Y Z : ℝ × ℝ) : Prop := 0 < orient X Y P * orient X Y Z

/-- The circle with center `P` and radius `r` touches the closed segment `XY`: the point
`T = X + t (Y - X)`, `0 ≤ t ≤ 1`, is at distance `r` from `P` and `PT ⊥ XY`. -/
def TouchesSide (P : ℝ × ℝ) (r : ℝ) (X Y : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    ((X.1 + t * (Y.1 - X.1) - P.1) * (Y.1 - X.1) +
        (X.2 + t * (Y.2 - X.2) - P.2) * (Y.2 - X.2) = 0) ∧
    ((X.1 + t * (Y.1 - X.1) - P.1) ^ 2 + (X.2 + t * (Y.2 - X.2) - P.2) ^ 2 = r ^ 2)

/-- Line `XY` is parallel to line `ZW`. -/
def Par (X Y Z W : ℝ × ℝ) : Prop := cross (Y - X) (W - Z) = 0

/-- Newton's theorem: the incenter of a tangential quadrilateral with at most one pair of
parallel sides lies on the line through the midpoints of the diagonals. -/
def Statement : Prop :=
  ∀ (A B C D P : ℝ × ℝ) (r : ℝ),
    IsConvexQuad A B C D →
    0 < r →
    InsideSide P A B C → InsideSide P B C D → InsideSide P C D A → InsideSide P D A B →
    TouchesSide P r A B → TouchesSide P r B C → TouchesSide P r C D → TouchesSide P r D A →
    ¬ (Par A B C D ∧ Par B C D A) →
    let E : ℝ × ℝ := ((A.1 + C.1) / 2, (A.2 + C.2) / 2)
    let F : ℝ × ℝ := ((B.1 + D.1) / 2, (B.2 + D.2) / 2)
    cross (F - E) (P - E) = 0

/-! ## Sanity section: all hypotheses hold at once

A kite circumscribed about the unit circle centred at the origin, cut out by the tangent
lines `y = -1`, `4x + 3y = 5`, `3x + 4y = 5`, `x = -1`:
`A = (-1,-1)`, `B = (2,-1)`, `C = (5/7,5/7)`, `D = (-1,2)`, touch points
`(0,-1)` (t = 1/3), `(4/5,3/5)` (t = 14/15), `(3/5,4/5)` (t = 1/15), `(-1,0)` (t = 2/3).
No two sides are parallel. -/

noncomputable section Sanity

def A₀ : ℝ × ℝ := (-1, -1)
def B₀ : ℝ × ℝ := (2, -1)
def C₀ : ℝ × ℝ := (5 / 7, 5 / 7)
def D₀ : ℝ × ℝ := (-1, 2)
def P₀ : ℝ × ℝ := (0, 0)

example : IsConvexQuad A₀ B₀ C₀ D₀ := by
  left; simp [orient, cross, A₀, B₀, C₀, D₀]; norm_num

example : InsideSide P₀ A₀ B₀ C₀ ∧ InsideSide P₀ B₀ C₀ D₀ ∧
    InsideSide P₀ C₀ D₀ A₀ ∧ InsideSide P₀ D₀ A₀ B₀ := by
  simp [InsideSide, orient, cross, A₀, B₀, C₀, D₀, P₀]; norm_num

example : TouchesSide P₀ 1 A₀ B₀ := ⟨1 / 3, by norm_num [A₀, B₀, P₀]⟩
example : TouchesSide P₀ 1 B₀ C₀ := ⟨14 / 15, by norm_num [B₀, C₀, P₀]⟩
example : TouchesSide P₀ 1 C₀ D₀ := ⟨1 / 15, by norm_num [C₀, D₀, P₀]⟩
example : TouchesSide P₀ 1 D₀ A₀ := ⟨2 / 3, by norm_num [D₀, A₀, P₀]⟩

example : ¬ Par A₀ B₀ C₀ D₀ ∧ ¬ Par B₀ C₀ D₀ A₀ := by
  simp [Par, cross, A₀, B₀, C₀, D₀]; norm_num

/-- The conclusion on the kite: E = (-1/7,-1/7), F = (1/2,1/2), P = (0,0) all on `y = x`. -/
example : cross (((B₀.1 + D₀.1) / 2, (B₀.2 + D₀.2) / 2) - ((A₀.1 + C₀.1) / 2, (A₀.2 + C₀.2) / 2))
    (P₀ - ((A₀.1 + C₀.1) / 2, (A₀.2 + C₀.2) / 2)) = 0 := by
  simp [cross, A₀, B₀, C₀, D₀, P₀]; norm_num

/-! ### Concrete checks that the hypotheses discriminate -/

/-- Listing the kite's vertices out of order (A, C, B, D) is not a convex quadrilateral. -/
example : ¬ IsConvexQuad A₀ C₀ B₀ D₀ := by
  simp [IsConvexQuad, orient, cross, A₀, B₀, C₀, D₀]; norm_num

/-- A square has both pairs of opposite sides parallel, so it is excluded
(there E = F and "line EF" is undefined). -/
example : Par (0, 0) (1, 0) (1, 1) (0, 1) ∧ Par (1, 0) (1, 1) (0, 1) (0, 0) := by
  simp [Par, cross]

/-- The unit circle about the origin does not touch the segment from (2,-1) to (3,-1)
(the foot of the perpendicular is (0,-1), outside the segment): `TouchesSide` really is
about the side segment, not its line. -/
example : ¬ TouchesSide P₀ 1 (2, -1) (3, -1) := by
  rintro ⟨t, ht0, -, h, -⟩
  norm_num [P₀] at h
  linarith

end Sanity

end TuriMath.NewtonQuadrilateralTheorem.B
