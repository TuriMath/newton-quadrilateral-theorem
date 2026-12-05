import Theorems.NewtonQuadrilateralTheorem.A
import Theorems.NewtonQuadrilateralTheorem.B

namespace TuriMath.NewtonQuadrilateralTheorem.Equiv

open EuclideanGeometry
open scoped Affine RealInnerProductSpace
open TuriMath.NewtonQuadrilateralTheorem.B (IsConvexQuad InsideSide TouchesSide Par orient cross)

abbrev Pl := EuclideanSpace ℝ (Fin 2)

/-- coordinates of a plane point as a pair -/
def g (x : Pl) : ℝ × ℝ := (x 0, x 1)

lemma inner2 (x y : Pl) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma dist2 (x y : Pl) : dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma lineMap0 (X Y : Pl) (t : ℝ) : (AffineMap.lineMap X Y t : Pl) 0 = X 0 + t * (Y 0 - X 0) := by
  simp [AffineMap.lineMap_apply_module]; ring
lemma lineMap1 (X Y : Pl) (t : ℝ) : (AffineMap.lineMap X Y t : Pl) 1 = X 1 + t * (Y 1 - X 1) := by
  simp [AffineMap.lineMap_apply_module]; ring

lemma touch_iff (X Y c : Pl) (r : ℝ) (hr : 0 < r) :
    (∃ T ∈ segment ℝ X Y, (⟨c, r⟩ : Sphere Pl).IsTangentAt T line[ℝ, X, Y]) ↔
      B.TouchesSide (g c) r (g X) (g Y) := by
  constructor
  · rintro ⟨T, hT, hs, hm, hle⟩
    rw [segment_eq_image_lineMap] at hT
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hT
    have hX := hle (left_mem_affineSpan_pair ℝ X Y)
    have hY := hle (right_mem_affineSpan_pair ℝ X Y)
    replace hX := Sphere.mem_orthRadius_iff_inner_left.1 hX
    replace hY := Sphere.mem_orthRadius_iff_inner_left.1 hY
    rw [inner2] at hX hY
    have hd := hs
    rw [EuclideanGeometry.mem_sphere, dist2] at hd
    have h0 := lineMap0 X Y t
    have h1 := lineMap1 X Y t
    simp only [vsub_eq_sub, PiLp.sub_apply] at hX hY
    simp only [g]
    refine ⟨t, ht0, ht1, ?_, ?_⟩
    · simp only [] at hX hY ⊢
      rw [h0, h1] at hX hY
      simp only at hX hY
      nlinarith [hX, hY]
    · have := (Real.sqrt_eq_iff_mul_self_eq (by positivity) hr.le).1 hd
      simp only
      nlinarith [this]
  · rintro ⟨t, ht0, ht1, h1, h2⟩
    refine ⟨AffineMap.lineMap X Y t, ?_, ?_, ?_, ?_⟩
    · rw [segment_eq_image_lineMap]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    · rw [EuclideanGeometry.mem_sphere, dist2, lineMap0, lineMap1]
      simp only [g] at h2
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) hr.le]
      show _ = r * r
      nlinarith [h2]
    · exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    · rw [affineSpan_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rw [SetLike.mem_coe, Sphere.mem_orthRadius_iff_inner_left, inner2]
      simp only [g] at h1
      simp only [vsub_eq_sub, PiLp.sub_apply, lineMap0, lineMap1]
      rcases hx with rfl | rfl <;> nlinarith [h1]


lemma cross_g (X Y Z W : Pl) :
    B.cross (g Y - g X) (g W - g Z) = (Y 0 - X 0) * (W 1 - Z 1) - (Y 1 - X 1) * (W 0 - Z 0) := by
  simp [B.cross, g]

lemma ne_zero_iff (v : Pl) : v ≠ 0 ↔ v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  constructor
  · intro h; by_contra h'; push Not at h'
    apply h; ext i; fin_cases i <;> simp [h'.1, h'.2]
  · rintro (h | h) rfl <;> simp at h

lemma mem_span_of_cross (u v : Pl) (hv : v ≠ 0) (h : u 0 * v 1 - u 1 * v 0 = 0) :
    u ∈ Submodule.span ℝ {v} := by
  rw [Submodule.mem_span_singleton]
  rcases (ne_zero_iff v).1 hv with h0 | h1
  · refine ⟨u 0 / v 0, ?_⟩
    ext i; fin_cases i
    · simp; field_simp
    · simp; field_simp; linarith
  · refine ⟨u 1 / v 1, ?_⟩
    ext i; fin_cases i
    · simp; field_simp; linarith
    · simp; field_simp

lemma cross_of_mem_span (u v : Pl) (h : u ∈ Submodule.span ℝ {v}) :
    u 0 * v 1 - u 1 * v 0 = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  simp; ring

lemma par_iff (X Y Z W : Pl) (hXY : X ≠ Y) (hZW : Z ≠ W) :
    line[ℝ, X, Y] ∥ line[ℝ, Z, W] ↔ B.Par (g X) (g Y) (g Z) (g W) := by
  rw [B.Par, cross_g]
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  simp only [direction_affineSpan, vectorSpan_pair, affineSpan_eq_bot]
  have hbot : (({X, Y} : Set Pl) = ∅ ↔ ({Z, W} : Set Pl) = ∅) :=
    ⟨fun h => absurd h (Set.insert_nonempty _ _).ne_empty,
     fun h => absurd h (Set.insert_nonempty _ _).ne_empty⟩
  have hu : X -ᵥ Y ≠ 0 := by simpa [sub_eq_zero] using hXY
  have hv : Z -ᵥ W ≠ 0 := by simpa [sub_eq_zero] using hZW
  rw [and_iff_left hbot]
  constructor
  · intro h
    have : X -ᵥ Y ∈ Submodule.span ℝ {Z -ᵥ W} := h ▸ Submodule.mem_span_singleton_self _
    have := cross_of_mem_span _ _ this
    simp at this; linarith
  · intro h
    have h' : (X -ᵥ Y) 0 * (Z -ᵥ W) 1 - (X -ᵥ Y) 1 * (Z -ᵥ W) 0 = 0 := by simp; linarith
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem]; exact mem_span_of_cross _ _ hv h'
    · rw [Submodule.span_singleton_le_iff_mem]
      exact mem_span_of_cross _ _ hu (by linarith)


lemma orient_g (X Y Z : Pl) :
    B.orient (g X) (g Y) (g Z) = (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) := by
  simp [B.orient, B.cross, g]

lemma orient_eq_zero_of_collinear (A B C : Pl) (h : Collinear ℝ ({A, B, C} : Set Pl)) :
    (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) = 0 := by
  rw [collinear_iff_of_mem (p₀ := A) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨r1, h1⟩ := hv B (by simp)
  obtain ⟨r2, h2⟩ := hv C (by simp)
  have e1 := congrArg (· 0) h1
  have e2 := congrArg (· 1) h1
  have e3 := congrArg (· 0) h2
  have e4 := congrArg (· 1) h2
  simp at e1 e2 e3 e4
  rw [e1, e2, e3, e4]; ring

/-- Real-number core: crossing diagonals give the orientations. -/
lemma orient_core (A0 A1 B0 B1 C0 C1 D0 D1 s u : ℝ)
    (e0 : A0 + s * (C0 - A0) = B0 + u * (D0 - B0))
    (e1 : A1 + s * (C1 - A1) = B1 + u * (D1 - B1)) :
    let K := (C0 - A0) * (D1 - B1) - (C1 - A1) * (D0 - B0)
    (B0 - A0) * (C1 - A1) - (B1 - A1) * (C0 - A0) = u * K ∧
    (C0 - B0) * (D1 - B1) - (C1 - B1) * (D0 - B0) = (1 - s) * K ∧
    (D0 - C0) * (A1 - C1) - (D1 - C1) * (A0 - C0) = (1 - u) * K ∧
    (A0 - D0) * (B1 - D1) - (A1 - D1) * (B0 - D0) = s * K := by
  intro K
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-(C1 - A1)) * e0 + (C0 - A0) * e1
  · linear_combination (D1 - B1) * e0 - (D0 - B0) * e1
  · linear_combination (C1 - A1) * e0 - (C0 - A0) * e1
  · linear_combination (-(D1 - B1)) * e0 + (D0 - B0) * e1

lemma convex_of_diag (A B C D : Pl) (hnc : ¬ Collinear ℝ ({A, B, C, D} : Set Pl))
    (hX : ∃ X, Sbtw ℝ A X C ∧ Sbtw ℝ B X D) :
    IsConvexQuad (g A) (g B) (g C) (g D) := by
  obtain ⟨X, h1, h2⟩ := hX
  rw [sbtw_iff_mem_image_Ioo_and_ne] at h1 h2
  obtain ⟨⟨s, ⟨hs0, hs1⟩, hs⟩, hAC⟩ := h1
  obtain ⟨⟨u, ⟨hu0, hu1⟩, hu⟩, hBD⟩ := h2
  have hsu : AffineMap.lineMap A C s = AffineMap.lineMap B D u := hs.trans hu.symm
  have e0 : A 0 + s * (C 0 - A 0) = B 0 + u * (D 0 - B 0) := by
    rw [← lineMap0, ← lineMap0, hsu]
  have e1 : A 1 + s * (C 1 - A 1) = B 1 + u * (D 1 - B 1) := by
    rw [← lineMap1, ← lineMap1, hsu]
  obtain ⟨o1, o2, o3, o4⟩ := orient_core _ _ _ _ _ _ _ _ s u e0 e1
  set K := (C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0) with hK
  have hK0 : K ≠ 0 := by
    intro hK0
    apply hnc
    have hp : C -ᵥ A ≠ 0 := by simpa [sub_eq_zero] using hAC.symm
    have hq : D - B ∈ Submodule.span ℝ {C -ᵥ A} := by
      apply mem_span_of_cross _ _ hp
      simp; linarith
    obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.1 hq
    have hl0 := congrArg (· 0) hl
    have hl1 := congrArg (· 1) hl
    simp at hl0 hl1
    rw [collinear_iff_of_mem (p₀ := A) (by simp)]
    refine ⟨C -ᵥ A, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · refine ⟨s - u * l, ?_⟩
      ext i; fin_cases i
      · simp; linear_combination (-1) * e0 + u * hl0
      · simp; linear_combination (-1) * e1 + u * hl1
    · exact ⟨1, by simp⟩
    · refine ⟨s - u * l + l, ?_⟩
      ext i; fin_cases i
      · simp; linear_combination (-1) * e0 + (u - 1) * hl0
      · simp; linear_combination (-1) * e1 + (u - 1) * hl1
  simp only [IsConvexQuad, orient_g, o1, o2, o3, o4]
  rcases lt_or_gt_of_ne hK0 with h | h
  · right
    exact ⟨mul_neg_of_pos_of_neg hu0 h, mul_neg_of_pos_of_neg (sub_pos.2 hs1) h,
      mul_neg_of_pos_of_neg (sub_pos.2 hu1) h, mul_neg_of_pos_of_neg hs0 h⟩
  · left
    exact ⟨mul_pos hu0 h, mul_pos (sub_pos.2 hs1) h, mul_pos (sub_pos.2 hu1) h, mul_pos hs0 h⟩


lemma frac_mem (x y : ℝ) (h : 0 < x ∧ 0 < y ∨ x < 0 ∧ y < 0) : 0 < x / (x + y) ∧ x / (x + y) < 1 := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨div_pos hx (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  · exact ⟨div_pos_of_neg_of_neg hx (by linarith), (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩

lemma diag_of_convex (A B C D : Pl) (h : IsConvexQuad (g A) (g B) (g C) (g D)) :
    ¬ Collinear ℝ ({A, B, C, D} : Set Pl) ∧ ∃ X, Sbtw ℝ A X C ∧ Sbtw ℝ B X D := by
  simp only [IsConvexQuad, orient_g] at h
  set o1 := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) with ho1
  set o2 := (C 0 - B 0) * (D 1 - B 1) - (C 1 - B 1) * (D 0 - B 0) with ho2
  set o3 := (D 0 - C 0) * (A 1 - C 1) - (D 1 - C 1) * (A 0 - C 0) with ho3
  set o4 := (A 0 - D 0) * (B 1 - D 1) - (A 1 - D 1) * (B 0 - D 0) with ho4
  have hne1 : o1 ≠ 0 := by rcases h with h | h <;> [exact h.1.ne'; exact h.1.ne]
  have hsum1 : o4 + o2 ≠ 0 := by
    rcases h with h | h <;> [exact (by linarith [h.2.1, h.2.2.2] : 0 < o4 + o2).ne';
      exact (by linarith [h.2.1, h.2.2.2] : o4 + o2 < 0).ne]
  have hsum2 : o1 + o3 ≠ 0 := by
    rcases h with h | h <;> [exact (by linarith [h.1, h.2.2.1] : 0 < o1 + o3).ne';
      exact (by linarith [h.1, h.2.2.1] : o1 + o3 < 0).ne]
  have hs := frac_mem o4 o2 (by rcases h with h | h <;> [left; right] <;> exact ⟨h.2.2.2, h.2.1⟩)
  have hu := frac_mem o1 o3 (by rcases h with h | h <;> [left; right] <;> exact ⟨h.1, h.2.2.1⟩)
  have hAC : A ≠ C := by
    rintro rfl; apply hne1; rw [ho1]; ring
  have hne2 : o2 ≠ 0 := by rcases h with h | h <;> [exact h.2.1.ne'; exact h.2.1.ne]
  have hBD : B ≠ D := by
    rintro rfl; apply hne2; rw [ho2]; ring
  refine ⟨?_, AffineMap.lineMap A C (o4 / (o4 + o2)), ?_, ?_⟩
  · intro hc
    apply hne1
    exact orient_eq_zero_of_collinear A B C (hc.subset (by intro x hx; simp at hx ⊢; tauto))
  · rw [sbtw_iff_mem_image_Ioo_and_ne]
    exact ⟨⟨_, hs, rfl⟩, hAC⟩
  · rw [sbtw_iff_mem_image_Ioo_and_ne]
    refine ⟨⟨o1 / (o1 + o3), hu, ?_⟩, hBD⟩
    ext i; fin_cases i
    · show (AffineMap.lineMap B D (o1 / (o1 + o3)) : Pl) 0 = (AffineMap.lineMap A C (o4 / (o4 + o2)) : Pl) 0
      rw [lineMap0, lineMap0]
      field_simp
      rw [ho1, ho2, ho3, ho4]; ring
    · show (AffineMap.lineMap B D (o1 / (o1 + o3)) : Pl) 1 = (AffineMap.lineMap A C (o4 / (o4 + o2)) : Pl) 1
      rw [lineMap1, lineMap1]
      field_simp
      rw [ho1, ho2, ho3, ho4]; ring


lemma core1 (u0 u1 v0 v1 w0 w1 : ℝ) (huv : u0 * v0 + u1 * v1 = 0)
    (hw : (w0 - v0) ^ 2 + (w1 - v1) ^ 2 = v0 ^ 2 + v1 ^ 2) :
    (u0 * w1 - u1 * w0) * (u0 * v1 - u1 * v0) = (u0 ^ 2 + u1 ^ 2) * (w0 ^ 2 + w1 ^ 2) / 2 := by
  linear_combination (-(u0 ^ 2 + u1 ^ 2) / 2) * hw - (u0 * w0 + u1 * w1) * huv

lemma side_facts (X Y P Q : ℝ × ℝ) (r t : ℝ)
    (hperp : (X.1 + t * (Y.1 - X.1) - P.1) * (Y.1 - X.1) +
        (X.2 + t * (Y.2 - X.2) - P.2) * (Y.2 - X.2) = 0)
    (hr2 : (X.1 + t * (Y.1 - X.1) - P.1) ^ 2 + (X.2 + t * (Y.2 - X.2) - P.2) ^ 2 = r ^ 2)
    (hQ : (Q.1 - P.1) ^ 2 + (Q.2 - P.2) ^ 2 = r ^ 2) :
    orient X Y Q * orient X Y P = ((Y.1 - X.1) ^ 2 + (Y.2 - X.2) ^ 2) *
      ((Q.1 - (X.1 + t * (Y.1 - X.1))) ^ 2 + (Q.2 - (X.2 + t * (Y.2 - X.2))) ^ 2) / 2 ∧
    orient X Y P ^ 2 = ((Y.1 - X.1) ^ 2 + (Y.2 - X.2) ^ 2) * r ^ 2 := by
  have hP : orient X Y P = (Y.1 - X.1) * (P.2 - (X.2 + t * (Y.2 - X.2))) -
      (Y.2 - X.2) * (P.1 - (X.1 + t * (Y.1 - X.1))) := by
    simp only [orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
  have hQo : orient X Y Q = (Y.1 - X.1) * (Q.2 - (X.2 + t * (Y.2 - X.2))) -
      (Y.2 - X.2) * (Q.1 - (X.1 + t * (Y.1 - X.1))) := by
    simp only [orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
  constructor
  · rw [hP, hQo]
    apply core1
    · linarith
    · nlinarith
  · rw [hP]
    nlinarith [hperp, hr2]


lemma aux1 (z w p : ℝ) (h : 0 < z * w) (h2 : p * z < 0) : w * p < 0 := by
  by_contra h'
  have h'' : 0 ≤ w * p := not_lt.1 h'
  have := mul_neg_of_pos_of_neg h h2
  nlinarith [mul_nonneg h'' (sq_nonneg z)]

lemma aux2 (t z p : ℝ) (h : 0 < t) (h2 : p * z < 0) : t * z * p < 0 := by
  have := mul_neg_of_pos_of_neg h h2
  linarith [(by ring : t * z * p = t * (p * z))]

lemma inside_side (X Y Z W P : ℝ × ℝ) (r : ℝ) (hr : 0 < r)
    (hZW : 0 < orient X Y Z * orient X Y W)
    (hXY : TouchesSide P r X Y) (hYZ : TouchesSide P r Y Z) (hWX : TouchesSide P r W X) :
    InsideSide P X Y Z := by
  obtain ⟨t, ht0, ht1, hperp, hr2⟩ := hXY
  obtain ⟨t2, ht20, ht21, -, hr22⟩ := hYZ
  obtain ⟨t3, ht30, ht31, -, hr23⟩ := hWX
  have hu : 0 < (Y.1 - X.1) ^ 2 + (Y.2 - X.2) ^ 2 := by
    by_contra hle
    have hs0 : (Y.1 - X.1) ^ 2 + (Y.2 - X.2) ^ 2 = 0 := le_antisymm (not_lt.1 hle) (by positivity)
    obtain ⟨h1', h2'⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hs0
    have h1 : Y.1 - X.1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h1'
    have h2 : Y.2 - X.2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h2'
    have : orient X Y Z = 0 := by simp only [orient, cross, Prod.fst_sub, Prod.snd_sub]; rw [h1, h2]; ring
    rw [this] at hZW; simp at hZW
  have hoZ : orient X Y Z ≠ 0 := by intro h; rw [h] at hZW; simp at hZW
  have hoW : orient X Y W ≠ 0 := by intro h; rw [h] at hZW; simp at hZW
  have f2 := side_facts X Y P (Y.1 + t2 * (Z.1 - Y.1), Y.2 + t2 * (Z.2 - Y.2)) r t hperp hr2 hr22
  have f3 := side_facts X Y P (W.1 + t3 * (X.1 - W.1), W.2 + t3 * (X.2 - W.2)) r t hperp hr2 hr23
  have hT2 : orient X Y (Y.1 + t2 * (Z.1 - Y.1), Y.2 + t2 * (Z.2 - Y.2)) = t2 * orient X Y Z := by
    simp only [orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
  have hT3 : orient X Y (W.1 + t3 * (X.1 - W.1), W.2 + t3 * (X.2 - W.2)) = (1 - t3) * orient X Y W := by
    simp only [orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
  rw [hT2] at f2
  rw [hT3] at f3
  obtain ⟨f2a, -⟩ := f2
  obtain ⟨f3a, hP2⟩ := f3
  have hoP : orient X Y P ≠ 0 := by
    intro h; rw [h] at hP2; have : 0 < ((Y.1 - X.1) ^ 2 + (Y.2 - X.2) ^ 2) * r ^ 2 := by positivity
    linarith
  unfold InsideSide
  by_contra hneg
  have hneg' : orient X Y P * orient X Y Z < 0 :=
    lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero hoP hoZ)
  have hn2 : 0 ≤ ((Y.1 + t2 * (Z.1 - Y.1)) - (X.1 + t * (Y.1 - X.1))) ^ 2 + ((Y.2 + t2 * (Z.2 - Y.2)) - (X.2 + t * (Y.2 - X.2))) ^ 2 := by positivity
  have hn3 : 0 ≤ ((W.1 + t3 * (X.1 - W.1)) - (X.1 + t * (Y.1 - X.1))) ^ 2 + ((W.2 + t3 * (X.2 - W.2)) - (X.2 + t * (Y.2 - X.2))) ^ 2 := by positivity
  have hWP : orient X Y W * orient X Y P < 0 :=
    aux1 (orient X Y Z) (orient X Y W) (orient X Y P) hZW hneg'
  have e2 : t2 = 0 := by
    by_contra hne
    have hpos : 0 < t2 := lt_of_le_of_ne ht20 (Ne.symm hne)
    have : 0 ≤ ((Y.1 - X.1) ^ 2 + (Y.2 - X.2) ^ 2) *
      (((Y.1 + t2 * (Z.1 - Y.1)) - (X.1 + t * (Y.1 - X.1))) ^ 2 + ((Y.2 + t2 * (Z.2 - Y.2)) - (X.2 + t * (Y.2 - X.2))) ^ 2) / 2 := by positivity
    have h5 : t2 * orient X Y Z * orient X Y P < 0 := by
      exact aux2 _ _ _ hpos hneg'
    linarith
  have e3 : t3 = 1 := by
    by_contra hne
    have hpos : 0 < 1 - t3 := sub_pos.2 (lt_of_le_of_ne ht31 hne)
    have : 0 ≤ ((Y.1 - X.1) ^ 2 + (Y.2 - X.2) ^ 2) *
      (((W.1 + t3 * (X.1 - W.1)) - (X.1 + t * (Y.1 - X.1))) ^ 2 + ((W.2 + t3 * (X.2 - W.2)) - (X.2 + t * (Y.2 - X.2))) ^ 2) / 2 := by positivity
    have h5 : (1 - t3) * orient X Y W * orient X Y P < 0 := by
      have := aux2 (1 - t3) (orient X Y W) (orient X Y P) hpos (by linarith [hWP, (by ring : orient X Y P * orient X Y W = orient X Y W * orient X Y P)])
      exact this
    linarith
  dsimp only at f2a f3a
  rw [e2] at f2a
  rw [e3] at f3a
  simp only [zero_mul, add_zero, sub_self, one_mul, add_sub_cancel] at f2a f3a
  have hA : (Y.1 - (X.1 + t * (Y.1 - X.1))) ^ 2 + (Y.2 - (X.2 + t * (Y.2 - X.2))) ^ 2 = 0 := by
    have := mul_eq_zero.1 (by linarith : ((Y.1 - X.1) ^ 2 + (Y.2 - X.2) ^ 2) *
      ((Y.1 - (X.1 + t * (Y.1 - X.1))) ^ 2 + (Y.2 - (X.2 + t * (Y.2 - X.2))) ^ 2) = 0)
    exact this.resolve_left hu.ne'
  have hB : (X.1 - (X.1 + t * (Y.1 - X.1))) ^ 2 + (X.2 - (X.2 + t * (Y.2 - X.2))) ^ 2 = 0 := by
    have := mul_eq_zero.1 (by linarith : ((Y.1 - X.1) ^ 2 + (Y.2 - X.2) ^ 2) *
      ((X.1 - (X.1 + t * (Y.1 - X.1))) ^ 2 + (X.2 - (X.2 + t * (Y.2 - X.2))) ^ 2) = 0)
    exact this.resolve_left hu.ne'
  obtain ⟨hA1, hA2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hA
  obtain ⟨hB1, hB2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hB
  have k1 := pow_eq_zero_iff (two_ne_zero) |>.1 hA1
  have k2 := pow_eq_zero_iff (two_ne_zero) |>.1 hA2
  have k3 := pow_eq_zero_iff (two_ne_zero) |>.1 hB1
  have k4 := pow_eq_zero_iff (two_ne_zero) |>.1 hB2
  have m1 : Y.1 - X.1 = 0 := by linarith
  have m2 : Y.2 - X.2 = 0 := by linarith
  rw [m1, m2] at hu
  simp at hu


/-- the plane point with the given coordinates -/
def f (p : ℝ × ℝ) : Pl := !₂[p.1, p.2]

@[simp] lemma g_f (p : ℝ × ℝ) : g (f p) = p := by simp [g, f]
@[simp] lemma f_g (x : Pl) : f (g x) = x := by
  ext i; fin_cases i <;> simp [g, f]
@[simp] lemma f0 (p : ℝ × ℝ) : f p 0 = p.1 := by simp [f]
@[simp] lemma f1 (p : ℝ × ℝ) : f p 1 = p.2 := by simp [f]

lemma midpoint0 (X Y : Pl) : (midpoint ℝ X Y) 0 = (X 0 + Y 0) / 2 := by
  simp [midpoint_eq_smul_add]; ring
lemma midpoint1 (X Y : Pl) : (midpoint ℝ X Y) 1 = (X 1 + Y 1) / 2 := by
  simp [midpoint_eq_smul_add]; ring

lemma line_iff (E F P : Pl) (hEF : E ≠ F) :
    P ∈ line[ℝ, E, F] ↔ (F 0 - E 0) * (P 1 - E 1) - (F 1 - E 1) * (P 0 - E 0) = 0 := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
    rw [← ha]
    rw [lineMap0, lineMap1]; ring
  · intro h
    have hv : F -ᵥ E ≠ 0 := by simpa [sub_eq_zero] using hEF.symm
    have hm : P -ᵥ E ∈ Submodule.span ℝ {F -ᵥ E} := by
      apply mem_span_of_cross _ _ hv
      simp; linarith
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hm
    have : P = AffineMap.lineMap E F a := by
      ext i; fin_cases i
      · have := congrArg (· 0) ha; simp at this ⊢; rw [lineMap0]; linarith
      · have := congrArg (· 1) ha; simp at this ⊢; rw [lineMap1]; linarith
    rw [this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

lemma convex_ne (A B C D : Pl) (h : IsConvexQuad (g A) (g B) (g C) (g D)) :
    A ≠ B ∧ B ≠ C ∧ C ≠ D ∧ D ≠ A := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> simp [IsConvexQuad, orient_g] at h

lemma conv_pos (A B C D : ℝ × ℝ) (h : IsConvexQuad A B C D) :
    0 < orient A B C * orient A B D := by
  have e : orient A B D = orient D A B := by simp only [orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
  rw [e]
  rcases h with h | h
  · exact mul_pos h.1 h.2.2.2
  · exact mul_pos_of_neg_of_neg h.1 h.2.2.2

lemma conv_rot (A B C D : ℝ × ℝ) (h : IsConvexQuad A B C D) : IsConvexQuad B C D A := by
  rcases h with h | h
  · left; exact ⟨h.2.1, h.2.2.1, h.2.2.2, h.1⟩
  · right; exact ⟨h.2.1, h.2.2.1, h.2.2.2, h.1⟩

lemma line_cross (E F P : Pl) (h : P ∈ line[ℝ, E, F]) :
    (F 0 - E 0) * (P 1 - E 1) - (F 1 - E 1) * (P 0 - E 0) = 0 := by
  obtain ⟨a, ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
  rw [← ha, lineMap0, lineMap1]; ring

end TuriMath.NewtonQuadrilateralTheorem.Equiv

namespace TuriMath.NewtonQuadrilateralTheorem

open EuclideanGeometry
open scoped Affine RealInnerProductSpace
open TuriMath.NewtonQuadrilateralTheorem.Equiv
open TuriMath.NewtonQuadrilateralTheorem.B (IsConvexQuad InsideSide TouchesSide Par orient cross)

theorem equiv : A.Statement ↔
    B.Statement := by
  constructor
  · intro hA
    unfold B.Statement
    intro A B C D P r hconv hr hi1 hi2 hi3 hi4 ht1 ht2 ht3 ht4 hnp E F
    have hc' : IsConvexQuad (g (f A)) (g (f B)) (g (f C)) (g (f D)) := by simpa using hconv
    obtain ⟨hnc, hX⟩ := diag_of_convex (f A) (f B) (f C) (f D) hc'
    obtain ⟨n1, n2, n3, n4⟩ := convex_ne _ _ _ _ hc'
    have key := hA (f A) (f B) (f C) (f D) ⟨f P, r⟩ hnc hX hr
      ((touch_iff _ _ _ r hr).2 (by simpa using ht1))
      ((touch_iff _ _ _ r hr).2 (by simpa using ht2))
      ((touch_iff _ _ _ r hr).2 (by simpa using ht3))
      ((touch_iff _ _ _ r hr).2 (by simpa using ht4))
      (by
        rintro ⟨p1, p2⟩
        apply hnp
        have q1 := (par_iff _ _ _ _ n1 n3).1 p1
        have q2 := (par_iff _ _ _ _ n2 n4).1 p2
        simp only [g_f] at q1 q2
        exact ⟨q1, q2⟩)
    have := line_cross _ _ _ key
    simp only [f0, f1, midpoint0, midpoint1] at this
    simp only [E, F, cross, Prod.fst_sub, Prod.snd_sub]
    linear_combination this
  · intro hB
    unfold A.Statement
    rintro A B C D ⟨c, r⟩ hnc hX hr ht1 ht2 ht3 ht4 hnp
    have c1 := convex_of_diag A B C D hnc hX
    have c2 := conv_rot _ _ _ _ c1
    have c3 := conv_rot _ _ _ _ c2
    have c4 := conv_rot _ _ _ _ c3
    obtain ⟨n1, n2, n3, n4⟩ := convex_ne _ _ _ _ c1
    have t1 := (touch_iff A B c r hr).1 ht1
    have t2 := (touch_iff B C c r hr).1 ht2
    have t3 := (touch_iff C D c r hr).1 ht3
    have t4 := (touch_iff D A c r hr).1 ht4
    have hnp' : ¬ (Par (g A) (g B) (g C) (g D) ∧ Par (g B) (g C) (g D) (g A)) := by
      rintro ⟨p1, p2⟩
      exact hnp ⟨(par_iff _ _ _ _ n1 n3).2 p1, (par_iff _ _ _ _ n2 n4).2 p2⟩
    have res := hB (g A) (g B) (g C) (g D) (g c) r c1 hr
      (inside_side _ _ _ _ _ r hr (conv_pos _ _ _ _ c1) t1 t2 t4)
      (inside_side _ _ _ _ _ r hr (conv_pos _ _ _ _ c2) t2 t3 t1)
      (inside_side _ _ _ _ _ r hr (conv_pos _ _ _ _ c3) t3 t4 t2)
      (inside_side _ _ _ _ _ r hr (conv_pos _ _ _ _ c4) t4 t1 t3)
      t1 t2 t3 t4 hnp'
    have hEF : midpoint ℝ A C ≠ midpoint ℝ B D := by
      intro h
      have h0 := congrArg (· 0) h
      have h1 := congrArg (· 1) h
      simp only [midpoint0, midpoint1] at h0 h1
      apply hnp'
      have hD0 : D 0 = A 0 + C 0 - B 0 := by linarith
      have hD1 : D 1 = A 1 + C 1 - B 1 := by linarith
      constructor
      · simp only [Par, cross_g]
        rw [hD0, hD1]; ring
      · simp only [Par, cross_g]
        rw [hD0, hD1]; ring
    show c ∈ line[ℝ, midpoint ℝ A C, midpoint ℝ B D]
    rw [line_iff _ _ _ hEF]
    simp only [cross, Prod.fst_sub, Prod.snd_sub, g] at res
    simp only [midpoint0, midpoint1]
    linear_combination res

end TuriMath.NewtonQuadrilateralTheorem
