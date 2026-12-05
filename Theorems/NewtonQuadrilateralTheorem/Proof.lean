import Theorems.NewtonQuadrilateralTheorem.A
import Theorems.NewtonQuadrilateralTheorem.B
import Theorems.NewtonQuadrilateralTheorem.Equiv

/-!
# Newton's theorem (quadrilateral): proof

Proved for statement B (coordinates) and transported to statement A by `equiv`.
Idea: write `len XY` for the side length.  Tangency gives `|orient X Y P| = r * len XY` with the
sign of the quadrilateral's orientation (P is inside each side), and Pitot's theorem
`len AB + len CD = len BC + len DA` from equal tangent lengths.  Then
`4 * cross (F - E) (P - E) = orient A B P + orient C D P - orient B C P - orient D A P`
(a ring identity) vanishes.
-/

namespace TuriMath.NewtonQuadrilateralTheorem

open TuriMath.NewtonQuadrilateralTheorem.B (IsConvexQuad InsideSide TouchesSide Par orient cross)

namespace Proof

/-- side length -/
noncomputable def len (X Y : ℝ × ℝ) : ℝ := Real.sqrt ((Y.1 - X.1) ^ 2 + (Y.2 - X.2) ^ 2)

lemma len_nonneg (X Y : ℝ × ℝ) : 0 ≤ len X Y := Real.sqrt_nonneg _

lemma len_sq (X Y : ℝ × ℝ) : len X Y ^ 2 = (Y.1 - X.1) ^ 2 + (Y.2 - X.2) ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma touch_orient (X Y P : ℝ × ℝ) (r : ℝ) (h : TouchesSide P r X Y) :
    orient X Y P ^ 2 = len X Y ^ 2 * r ^ 2 := by
  obtain ⟨t, -, -, hperp, hr2⟩ := h
  rw [len_sq]
  have := Equiv.side_facts X Y P (X.1 + t * (Y.1 - X.1), X.2 + t * (Y.2 - X.2)) r t hperp hr2 hr2
  exact this.2

/-- Pitot's half: side length is the sum of the two tangent lengths. -/
lemma touch_len (X Y P : ℝ × ℝ) (r : ℝ) (h : TouchesSide P r X Y) :
    len X Y = Real.sqrt ((X.1 - P.1) ^ 2 + (X.2 - P.2) ^ 2 - r ^ 2) +
      Real.sqrt ((Y.1 - P.1) ^ 2 + (Y.2 - P.2) ^ 2 - r ^ 2) := by
  obtain ⟨t, ht0, ht1, hperp, hr2⟩ := h
  have hl := len_nonneg X Y
  have hl2 := len_sq X Y
  have e1 : (X.1 - P.1) ^ 2 + (X.2 - P.2) ^ 2 - r ^ 2 = (t * len X Y) ^ 2 := by
    rw [mul_pow, hl2]; linear_combination hr2 - 2 * t * hperp
  have e2 : (Y.1 - P.1) ^ 2 + (Y.2 - P.2) ^ 2 - r ^ 2 = ((1 - t) * len X Y) ^ 2 := by
    rw [mul_pow, hl2]; linear_combination hr2 + 2 * (1 - t) * hperp
  rw [e1, e2, Real.sqrt_sq (by positivity), Real.sqrt_sq (mul_nonneg (by linarith) hl)]
  ring

lemma orient_val (oP z l r : ℝ) (h : 0 < oP * z) (h2 : oP ^ 2 = l ^ 2 * r ^ 2) (hl : 0 ≤ l)
    (hr : 0 < r) : (0 < z → oP = r * l) ∧ (z < 0 → oP = -(r * l)) := by
  have h3 : oP ^ 2 = (r * l) ^ 2 := by rw [h2]; ring
  have hrl : 0 ≤ r * l := mul_nonneg hr.le hl
  constructor
  · intro hz
    have : 0 < oP := by by_contra hn; nlinarith
    exact (sq_eq_sq₀ this.le hrl).1 h3
  · intro hz
    have : oP < 0 := by by_contra hn; nlinarith
    have := (sq_eq_sq₀ (neg_nonneg.2 this.le) hrl).1 (by rw [neg_sq]; exact h3)
    linarith

theorem stmtB : B.Statement := by
  intro A B C D P r hconv hr i1 i2 i3 i4 t1 t2 t3 t4 hnp E F
  have pit : len A B + len C D = len B C + len D A := by
    rw [touch_len _ _ _ _ t1, touch_len _ _ _ _ t2, touch_len _ _ _ _ t3, touch_len _ _ _ _ t4]
    ring
  have q1 := touch_orient _ _ _ _ t1
  have q2 := touch_orient _ _ _ _ t2
  have q3 := touch_orient _ _ _ _ t3
  have q4 := touch_orient _ _ _ _ t4
  have hkey : 4 * cross (F - E) (P - E) =
      orient A B P + orient C D P - orient B C P - orient D A P := by
    simp only [E, F, orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
  rcases hconv with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
  · have e1 := (orient_val _ _ _ _ i1 q1 (len_nonneg _ _) hr).1 c1
    have e2 := (orient_val _ _ _ _ i2 q2 (len_nonneg _ _) hr).1 c2
    have e3 := (orient_val _ _ _ _ i3 q3 (len_nonneg _ _) hr).1 c3
    have e4 := (orient_val _ _ _ _ i4 q4 (len_nonneg _ _) hr).1 c4
    linear_combination (1 / 4 : ℝ) * hkey + (1 / 4 : ℝ) * (e1 + e3 - e2 - e4) + (1/4 : ℝ) * r * pit
  · have e1 := (orient_val _ _ _ _ i1 q1 (len_nonneg _ _) hr).2 c1
    have e2 := (orient_val _ _ _ _ i2 q2 (len_nonneg _ _) hr).2 c2
    have e3 := (orient_val _ _ _ _ i3 q3 (len_nonneg _ _) hr).2 c3
    have e4 := (orient_val _ _ _ _ i4 q4 (len_nonneg _ _) hr).2 c4
    linear_combination (1 / 4 : ℝ) * hkey + (1 / 4 : ℝ) * (e1 + e3 - e2 - e4) - (1/4 : ℝ) * r * pit

end Proof

/-- **Newton's theorem (quadrilateral)**, statement A. -/
theorem main : A.Statement := equiv.2 Proof.stmtB

end TuriMath.NewtonQuadrilateralTheorem
