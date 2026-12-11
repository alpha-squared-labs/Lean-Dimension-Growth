/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionCoverMoment
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts

/-! The square of the actual auxiliary degrees on proper short cubic sections in the short-section
counts in dimensions five through seven. Each covering equation uses the same sheared frame for
its coefficient height and its original points. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Geometric integrality in one spanning frame passes to every basis
of the same subspace over K. -/
theorem properSection_geoForm_in_basis {K : Type} [Field K] [CharZero K] {n r d : ℕ}
    (F : Poly K n) {U : Submodule K (Vec K n)} (rank : finrank K U = r)
    (proper : ∃ z : Fin r → Vec K n, Submodule.span K (Set.range z) = U ∧ geoForm d (restricted F z))
    (b : Basis (Fin r) K U) : geoForm d (linearPullback (frameEmbedding b) F) := by
  obtain ⟨z,span,integral⟩ := proper
  have ind : LinearIndependent K z := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Fintype.card_fin]; exact (span ▸ rank).symm)
  obtain ⟨b₀, _, eq⟩ := sectionBasis_of_columns F ind span
  let e := b₀.equivFun.symm.trans b.equivFun
  apply surjectiveQuotient_geoForm e.toLinearMap e.surjective (eq ▸ integral)
  intro x
  rw [eval_linearPullback, eval_linearPullback]
  simp [e, frameEmbedding]

/-- Pick the initial minimum frames simultaneously, before any shear is chosen. -/
theorem sectionMinimumFrames_exist (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ seed : Submodule K (Vec K n) → Fin 4 → Vec K n,
      ∀ U : Submodule K (Vec K n), finrank K U = 4 → sectionMinFrame U (seed U) 2 := by
  classical
  have existsFrame (U : Submodule K (Vec K n)) : ∃ z : Fin 4 → Vec K n,
      finrank K U = 4 → sectionMinFrame U z 2 := by
    by_cases rank : finrank K U = 4
    · obtain ⟨z,ind,span,box⟩ := frame_of_minimumWidths U rank (fun i ↦ 2*relMinimum U (i.val+1)) (fun _ ↦ le_rfl)
      exact ⟨z,fun _ ↦ ⟨ind,span,box⟩⟩
    · exact ⟨0,fun h ↦ (rank h).elim⟩
  exact Classical.axiomOfChoice existsFrame

private theorem auxiliaryDegree_square {u a s B X H θ : ℝ}
    (hu : 0 ≤ u) (ha : 1 ≤ a) (hs : 1 ≤ s) (hx : 0 < X) (xb : X ≤ B)
    (ph : 0 < H) (hθ : 0 < θ)
    (cover : u ≤ a*(s*X)^θ*(1+(s*X)^(Real.sqrt 3/2)*H^(-1/(6*Real.sqrt 3)))) :
    u^2 ≤ (2*(a*s^θ)^2*s^Real.sqrt 3)*B^(2*θ)*
      (1+X^Real.sqrt 3*H^(-(1/(3*Real.sqrt 3)))) := by
  let t := Real.sqrt 3
  let y := (s*X)^(t/2)*H^(-1/(6*t))
  let w := X^t*H^(-(1/(3*t)))
  have pt : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have ps := zero_lt_one.trans_le hs
  have pb := hx.trans_le xb
  have scale : 1 ≤ s^t := Real.one_le_rpow hs pt.le
  have square : y^2 = s^t*w := by
    dsimp only [y,w]
    rw [mul_pow, ← Real.rpow_mul_natCast (mul_pos ps hx).le, ← Real.rpow_mul_natCast ph.le]
    push_cast
    rw [show t/2*2 = t by ring, show -1/(6*t)*2 = -(1/(3*t)) by field_simp; norm_num,
      Real.mul_rpow ps.le hx.le]
    ring
  have sum : (1+y)^2 ≤ 2*s^t*(1+w) := calc
    _ ≤ 2*(1+y^2) := by nlinarith [sq_nonneg (1-y)]
    _ ≤ _ := by rw [square]; linarith
  have bound : u ≤ a*(s*B)^θ*(1+y) := cover.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_pos ps hx).le
      (mul_le_mul_of_nonneg_left xb ps.le) hθ.le) (zero_le_one.trans ha))
    (by positivity))
  calc
    _ ≤ (a*(s*B)^θ*(1+y))^2 := pow_le_pow_left₀ hu bound 2
    _ ≤ (a*(s*B)^θ)^2*(2*s^t*(1+w)) := by rw [mul_pow]; gcongr
    _ = _ := by
      rw [Real.mul_rpow ps.le pb.le, show (a*(s^θ*B^θ))^2 = (a*s^θ)^2*(B^θ)^2 by ring,
        ← Real.rpow_mul_natCast pb.le, show θ*(2:ℕ) = 2*θ by push_cast; ring]
      ring

/-- Given AUX, for any finite family of proper integral sections at the
flag cutoff, there are actual covering equations in maximizing shears
of the specified minimum frames. They cover all original points of
height ≤ B on each section, and the sum of their squared degrees fits
the dimension-growth budget. -/
theorem shortSections_squaredAuxiliaryDegrees (aux : Claim.surfaceAndConicCovers)
    (K : Type) [Field K] [NumberField K] (m : ℕ) (dims : m+1 = 7 ∨ m+1 = 8 ∨ m+1 = 9)
    {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ C a s : ℝ, 0 < C ∧ 2 ≤ a ∧ 1 ≤ s ∧ ∀ (F : Poly K (m+1)) (B R : ℝ),
      F.IsHomogeneous 3 → F ≠ 0 → 2 ≤ B → coeffHeight F ≤ B^A → 1 ≤ R →
      R ≤ A*B^((m+1-4:ℝ)/m) →
      ∀ seed : Submodule K (Vec K (m+1)) → Fin 4 → Vec K (m+1),
      (∀ U : Submodule K (Vec K (m+1)), finrank K U = 4 → sectionMinFrame U (seed U) 2) →
      ∀ S : Finset (Submodule K (Vec K (m+1))),
      (∀ U ∈ S, finrank K U = 4 ∧ planeHeight U ≤ R ∧
        ∃ z : Fin 4 → Vec K (m+1), Submodule.span K (Set.range z) = U ∧ geoForm 3 (restricted F z)) →
      ∃ (b : (U : S) → Basis (Fin 4) K U.val) (u : S → ℕ) (G : S → Poly K 4),
        (∀ U : S, integralFirstColumnShear (seed U.val) (fun i ↦ (b U i : Vec K (m+1))) ∧
          coeffHeight (linearPullback (frameEmbedding (b U)) F) = sSup (sectionShearHeights F U.val (seed U.val) a) ∧
          (G U).IsHomogeneous (u U) ∧ ¬ linearPullback (frameEmbedding (b U)) F ∣ G U ∧
          ∀ x ∈ atHeight (hypersurface F) B, ∀ hx : x ∈ linearPoints U.val,
            framePoint (b U) ⟨x,hx⟩ ∈ atHeight (hypersurface (G U)) (s*(B/relMinimum U.val 1))) ∧
        ∑ U : S, (u U : ℝ)^2 ≤ C*B^((m+1-2:ℝ)+ε) := by
  classical
  let n := (m:ℝ)+1
  let q := (n-4)/m
  let d := n-2
  let t := Real.sqrt 3
  let θ := ε/4
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have pm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hq : q ≤ 1 := (div_le_iff₀ pm).mpr (by dsimp only [n]; linarith)
  have countExponent : q*n < d := by
    have h := (shortSection_exponents dims).2.2.1
    push_cast at h
    simpa only [q,n,d,add_sub_cancel_right] using h
  obtain ⟨v,a,hv,ha,weights⟩ := shortSection_coverWeightAtCutoff K m dims hA hθ
  obtain ⟨M,hM,first⟩ := firstMinimum_pow_le_planeHeight K (m+1)
  obtain ⟨c₁,hc₁,coords⟩ := shortBasis_coordinateHeight K (m+1) 4 (by decide) a (by linarith)
  obtain ⟨g,hg,spaces⟩ := ambientSubspaces_height_count K (m+1) 4 (by decide) θ hθ
  obtain ⟨e₀,covers⟩ := aux K θ hθ
  let e := max 1 e₀
  let s := max c₁ (2*M*A)
  let k := 2*(e*s^θ)^2*s^t
  let l := g*A^(n+θ)
  have he : 1 ≤ e := le_max_left ..
  have hs : 1 ≤ s := (show 1 ≤ 2*M*A by nlinarith [mul_le_mul hM hA zero_le_one (zero_le_one.trans hM)]).trans (le_max_right ..)
  have hk : 0 < k := by dsimp only [k]; positivity
  have hl : 0 < l := by dsimp only [l]; positivity
  refine ⟨k*(l+v),a,s,by positivity,ha,hs,?_⟩
  intro F B R hom nf hB coeff hR cap seed start S members
  have unit : 1 ≤ B := by linarith
  have pb := zero_lt_one.trans_le unit
  let h (U : Submodule K (Vec K (m+1))) := sSup (sectionShearHeights F U (seed U) a)
  have dominates := sectionShearHeight_dominatesShears F ha seed start
  let μ (U : S) := relMinimum U.val 1
  have minUnit (U : S) : 1 ≤ μ U := relMinimum_one_le U.val (by decide) (by have := (members U.val U.property).1; omega)
  have cutoff := cap.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le unit hq).trans_eq (Real.rpow_one B)) (zero_le_one.trans hA))
  have Tunit (U : S) : 2 ≤ s*(B/μ U) := by
    obtain ⟨rank, height, _⟩ := members U.val U.property
    have minimum := first U.val (by omega)
    rw [rank] at minimum
    have bound : μ U ≤ M*(A*B) := ((le_self_pow₀ (minUnit U) (by decide : 4 ≠ 0)).trans minimum).trans
      (mul_le_mul_of_nonneg_left (height.trans cutoff) (zero_le_one.trans hM))
    rw [← mul_div_assoc, le_div_iff₀ (zero_lt_one.trans_le (minUnit U))]
    calc
      2*μ U ≤ 2*(M*(A*B)) := by gcongr
      _ ≤ s*B := by rw [show 2*(M*(A*B)) = 2*M*A*B by ring]; gcongr; exact le_max_right ..
  choose z shear frame top using fun U : S ↦ sectionShearHeight_attained F (start U.val (members _ U.property).1) ha
  choose b cols eq using fun U : S ↦ sectionBasis_of_columns F (frame U).1 (frame U).2.1
  let P (U : S) := linearPullback (frameEmbedding (b U)) F
  have geo (U : S) : geoForm 3 (P U) := properSection_geoForm_in_basis F
    (members _ U.property).1 (members _ U.property).2.2 (b U)
  have maxHeight (U : S) : coeffHeight (P U) = h U.val := (congrArg coeffHeight (eq U)).trans (top U).symm
  choose u G degree homogeneous proper cover using fun U : S ↦
    (covers (s*(B/μ U)) (Tunit U)).1 (P U) (geo U)
  let w (U : Submodule K (Vec K (m+1))) := (B/relMinimum U 1)^t*(h U)^(-(1/(3*t)))
  have deg (U : S) : (u U : ℝ)^2 ≤ k*B^(2*θ)*(1+w U.val) := by
    have bound := degree U
    rw [maxHeight U] at bound
    have ph : 0 < h U.val := (dominates U.val (members _ U.property).1).1
    have X := div_pos pb (zero_lt_one.trans_le (minUnit U))
    apply auxiliaryDegree_square (Nat.cast_nonneg _) he hs X (div_le_self pb.le (minUnit U)) ph hθ
    exact bound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (by positivity))
  refine ⟨b,u,G,fun U ↦ ⟨?_,maxHeight U,homogeneous U,proper U,?_⟩,?_⟩
  · simpa only [cols U] using shear U
  · intro x hx inside
    have height : (framePoint (b U) ⟨x,inside⟩).mulHeight ≤ s*(B/μ U) := by
      change (Projectivization.mk K _ _).mulHeight ≤ _
      rw [Projectivization.mulHeight_mk]
      have bh := coords U.val (members _ U.property).1 (b U)
        (fun i ↦ (cols U i) ▸ (frame U).2.2 i) x inside
      calc
        _ ≤ c₁*x.mulHeight/μ U := bh
        _ ≤ s*B/μ U := div_le_div_of_nonneg_right (mul_le_mul (le_max_left ..) hx.2 x.mulHeight_pos.le
          (zero_le_one.trans hs)) (zero_le_one.trans (minUnit U))
        _ = _ := mul_div_assoc ..
    exact ⟨cover U ⟨framePoint_mem_section (b U) _ hom hx.1, height⟩, height⟩
  · have indices := spaces R hR
    have subset : (S : Set _) ⊆ {U : Submodule K (Vec K (m+1)) | finrank K U = 4 ∧ planeHeight U ≤ R} :=
      fun U mem ↦ ⟨(members U mem).1, (members U mem).2.1⟩
    have card : (S.card:ℝ) ≤ l*B^(d+θ) := calc
      _ ≤ g*R^(n+θ) := (Nat.cast_le.mpr (by simpa using Set.ncard_le_ncard subset indices.1)).trans
        (by simpa only [n,Nat.cast_add,Nat.cast_one] using indices.2)
      _ ≤ g*(A*B^q)^(n+θ) := by gcongr
      _ = l*B^(q*(n+θ)) := by
        rw [Real.mul_rpow (zero_le_one.trans hA) (Real.rpow_nonneg pb.le _), ← Real.rpow_mul pb.le]; dsimp only [l]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit
        (by nlinarith [mul_le_mul_of_nonneg_right hq hθ.le])) hl.le
    have total := weights F B R hom nf unit coeff hR cap h dominates S members
    have budget : ∑ U : S, (1+w U.val) ≤ (l+v)*B^(d+θ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one,
        Finset.sum_coe_sort, add_mul]
      exact add_le_add card total
    calc
      _ ≤ ∑ U : S, k*B^(2*θ)*(1+w U.val) := Finset.sum_le_sum (fun U _ ↦ deg U)
      _ ≤ k*B^(2*θ)*((l+v)*B^(d+θ)) := by rw [← Finset.mul_sum]; gcongr
      _ = (k*(l+v))*B^(2*θ+(d+θ)) := by rw [Real.rpow_add pb (2*θ) (d+θ)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit
        (by dsimp only [θ,d,n]; linarith)) (by positivity)

end DimensionGrowth
