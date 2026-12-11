/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionConicCost
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ProjectiveCubicCoefficients
public import DimensionGrowth.Proofs.ExponentialSums.Differencing.GoodSectionSum
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import Mathlib.Data.Set.Card.Arithmetic

/-! The good three-space sections of the short-section counts in dimensions five through seven at
the flag cutoff. The same auxiliary equation pays for all its nonlinear components. The lines are
counted in the original number-field projective embedding. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Substituting the height cutoff, with a common small loss for the
number of first-minimum bins and the height of the point. -/
theorem shortSection_cutoff_power {B R A q γ β d θ : ℝ} (hB : 1 ≤ B) (hR : 0 ≤ R) (hA : 1 ≤ A)
    (cap : R ≤ A*B^q) (hq : q ≤ 1) (hγ : 0 ≤ γ) (hθ : 0 ≤ θ) (budget : q*γ+β ≤ d) :
    R^(γ+θ)*B^β ≤ A^(γ+θ)*B^(d+θ) := by
  have pb := zero_lt_one.trans_le hB
  have pa := zero_le_one.trans hA
  calc
    _ ≤ (A*B^q)^(γ+θ)*B^β := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hR cap (add_nonneg hγ hθ)) (Real.rpow_nonneg pb.le _)
    _ = A^(γ+θ)*B^(q*(γ+θ)+β) := by
      rw [Real.mul_rpow pa (Real.rpow_nonneg pb.le _), ← Real.rpow_mul pb.le, Real.rpow_add pb]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB
      (by nlinarith [mul_le_mul_of_nonneg_right hq hθ])) (Real.rpow_nonneg pa _)

/-- Inject original points into a specified cut in the same frame in
which its auxiliary form covers their images. -/
theorem originalPoints_on_frameCut {K : Type} [Field K] [NumberField K] {n r δ : ℕ}
    {U : Submodule K (Vec K n)} (b : Basis (Fin r) K U) {F : Poly K n} {G : Poly K r}
    (hom : F.IsHomogeneous δ) (S : Set (Point K r)) {B T H : ℝ}
    (covered : ∀ x ∈ atHeight (hypersurface F) B, ∀ hx : x ∈ linearPoints U,
      framePoint b ⟨x,hx⟩ ∈ atHeight (hypersurface G) T)
    (target : CardBound (atHeight ((hypersurface (linearPullback (frameEmbedding b) F) ∩ hypersurface G) ∩ S) T) H) :
    CardBound (atHeight {x ∈ hypersurface F | ∃ hx : x ∈ linearPoints U, framePoint b ⟨x,hx⟩ ∈ S} B) H := by
  let X := atHeight {x ∈ hypersurface F | ∃ hx : x ∈ linearPoints U, framePoint b ⟨x,hx⟩ ∈ S} B
  let Y := atHeight ((hypersurface (linearPullback (frameEmbedding b) F) ∩ hypersurface G) ∩ S) T
  let lift (x : X) : linearPoints U := ⟨x.val,x.property.1.2.choose⟩
  have hit (x : X) := covered x.val ⟨x.property.1.1,x.property.2⟩ (lift x).property
  let f (x : X) : Y := ⟨framePoint b (lift x),
    ⟨⟨framePoint_mem_section b _ hom x.property.1.1,(hit x).1⟩,x.property.1.2.choose_spec⟩,(hit x).2⟩
  have inj : Function.Injective f := fun x y eq ↦ Subtype.ext (congrArg
    (fun z : linearPoints U ↦ z.val) (framePoint_injective b (congrArg Subtype.val eq)))
  have : Finite Y := target.1.to_subtype
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at le
  exact ⟨atHeight_finite _ _, (Nat.cast_le.mpr le).trans target.2⟩

/-- Every rational point on a good short section, including its lines
and conics, at the cutoffs in seven, eight and nine variables. -/
theorem goodShortSections_of_curves (curveBounds : ProjectiveCurvePointBounds) (aux : Claim.surfaceAndConicCovers)
    (conics : Claim.residualConics) (lineEstimate : Claim.lineCount) (surfaceGeometry : Claim.ruledSurfaceGeometry)
    (K : Type) [Field K] [NumberField K] (m : ℕ)
    (dims : m+1 = 7 ∨ m+1 = 8 ∨ m+1 = 9) {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)) (B R : ℝ), geoForm 3 F → 2 ≤ B → 1 ≤ R →
      R ≤ A*B^((m+1-4:ℝ)/m) →
      CardBound (atHeight {x ∈ hypersurface F | ∃ U : Submodule K (Vec K (m+1)),
        finrank K U = 4 ∧ planeHeight U ≤ R ∧ ¬badSurfaceSection (geometric F) (baseSpace U) ∧
        x ∈ linearPoints U} B) (C*B^((m+1-2:ℝ)+ε)) := by
  classical
  apply projectiveCubic_count_of_boundedCoefficients K m hA hε (fun F R ↦
    {x ∈ hypersurface F | ∃ U : Submodule K (Vec K (m+1)), finrank K U = 4 ∧ planeHeight U ≤ R ∧
      ¬badSurfaceSection (geometric F) (baseSpace U) ∧ x ∈ linearPoints U}) (fun _ _ _ h ↦ h.1)
  intro A hA
  let θ := ε/2
  let β : ℝ := 11/7
  let γ := (m:ℝ)+(1-β/4)
  let q := (m+1-4:ℝ)/m
  let d := (m+1-2:ℝ)
  have hθ := half_pos hε
  have hβ : 0 ≤ β := by norm_num [β]
  have hγ : 0 ≤ γ := by dsimp only [γ,β]; positivity
  have pm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hq : q ≤ 1 := (div_le_iff₀ pm).mpr (by linarith)
  have nonlinear : q*γ+β < d := by
    have cases : m = 6 ∨ m = 7 ∨ m = 8 := by omega
    rcases cases with rfl | rfl | rfl <;> norm_num [β,γ,q,d]
  have linear : q*m+2 = d := by dsimp only [q,d]; field_simp; ring
  obtain ⟨v,a,s,hv,_,hs,cuts⟩ := shortSections_squaredAuxiliaryDegrees aux K m dims hA hθ
  obtain ⟨c,hc,cut⟩ := cubicCut_offLines_of_curves curveBounds conics K hθ
  obtain ⟨w,hw,weight⟩ := shortSection_minimum_weight K m β θ hβ (by norm_num [β]) hθ
  obtain ⟨H,hH,geometry⟩ := goodSurfaceLines_of_ruledGeometry surfaceGeometry K
  obtain ⟨l,hl,short⟩ := shortAmbientLinePoints lineEstimate K m θ hθ
  obtain ⟨g,hg,long⟩ := longSectionLinePoints lineEstimate K m H θ hH hθ
  obtain ⟨_,_,ambient⟩ := ambientSubspaces_height_count K (m+1) 4 (by decide) θ hθ
  obtain ⟨seed,start⟩ := sectionMinimumFrames_exist K (m+1)
  let k := s^β*w*A^(γ+θ)
  let k' := (A+1)*A^((m:ℝ)+θ)
  have hk : 0 < k := by dsimp only [k]; positivity
  have hk' : 0 < k' := by dsimp only [k']; positivity
  refine ⟨c*s^θ*(v+k)+(l+g)*k',by positivity,?_⟩
  intro F B R hf hB coeff hR cap
  have unit : 1 ≤ B := by linarith
  have pb := zero_lt_one.trans_le unit
  have ps := zero_lt_one.trans_le hs
  let good := {U : Submodule K (Vec K (m+1)) | finrank K U = 4 ∧ planeHeight U ≤ R ∧
    ¬badSurfaceSection (geometric F) (baseSpace U)}
  have finite : good.Finite := (ambient R hR).1.subset (fun _ h ↦ ⟨h.1,h.2.1⟩)
  let S := finite.toFinset
  have member (U : S) : U.val ∈ good := finite.mem_toFinset.mp U.property
  have small (U) (h : U ∈ S) : finrank K U = 4 ∧ planeHeight U ≤ R :=
    ⟨(member ⟨U,h⟩).1,(member ⟨U,h⟩).2.1⟩
  have proper (U) (h : U ∈ S) : U ∈ properSectionsAtMost F R := by
    obtain ⟨ind,span,_⟩ := start U (small U h).1
    obtain ⟨b,_,eq⟩ := sectionBasis_of_columns F ind span
    exact ⟨(small U h).1,(small U h).2,seed U,span,eq ▸ (goodSurface_in_frame b hf.1 (member ⟨U,h⟩).2.2).1⟩
  obtain ⟨b,u,G,data,squares⟩ := cuts F B R hf.1 hf.irreducible.ne_zero hB coeff hR cap seed start S proper
  let P (U : S) := linearPullback (frameEmbedding (b U)) F
  have geo (U : S) := goodSurface_in_frame (b U) hf.1 (member U).2.2
  have regular (U : S) := geometry (P U) (geo U).1 (geo U).2.1 (geo U).2.2
  let T (U : S) := s*(B/relMinimum U.val 1)
  let pts (U : S) := atHeight {x ∈ hypersurface F | ∃ hx : x ∈ linearPoints U.val,
    framePoint (b U) ⟨x,hx⟩ ∈ offSurfaceLines (P U)} B
  have per (U : S) : CardBound (pts U) (c*(s*B)^θ*((u U:ℝ)^2+(T U)^β)) := by
    have minUnit := relMinimum_one_le U.val (by decide : 1 ≤ 1) (by have := (member U).1; omega)
    have pmu := zero_lt_one.trans_le minUnit
    have pt : 0 < T U := mul_pos ps (div_pos pb pmu)
    obtain ⟨_,_,homG,properG,covered⟩ := data U
    have localPts := cut (P U) (G U) (u U) (geo U).1 (regular U).1 homG properG (T U) pt
    apply (originalPoints_on_frameCut (b U) hf.1 (offSurfaceLines (P U)) covered localPts).weaken
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow pt.le (mul_le_mul_of_nonneg_left (div_le_self pb.le minUnit) ps.le) hθ.le) hc.le)
      (add_nonneg (sq_nonneg _) (Real.rpow_nonneg pt.le _))
  have weights : ∑ U : S, (T U)^β ≤ k*B^(d+θ) := calc
    _ = s^β*∑ U ∈ S, (B/relMinimum U 1)^β := by
      have split (U : S) : (T U)^β = s^β*(B/relMinimum U.val 1)^β :=
        Real.mul_rpow ps.le (div_nonneg pb.le (zero_le_one.trans
          (relMinimum_one_le U.val (by decide : 1 ≤ 1) (by have := (member U).1; omega))))
      simp only [split, ← Finset.mul_sum]
      rw [S.sum_coe_sort (fun U ↦ (B/relMinimum U 1)^β)]
    _ ≤ s^β*(w*(R^(γ+θ)*B^β)) := by gcongr; exact weight B R hB hR S small
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (shortSection_cutoff_power unit (zero_le_one.trans hR) hA cap hq hγ hθ.le nonlinear.le) hw.le)
      (Real.rpow_nonneg ps.le _)).trans_eq (by dsimp only [k]; ring)
  have off : CardBound (⋃ U : S, pts U) (c*s^θ*(v+k)*B^(d+ε)) := by
    refine ⟨Set.finite_iUnion (fun U ↦ (per U).1),?_⟩
    calc
      _ ≤ ∑ U : S, ((pts U).ncard:ℝ) := by exact_mod_cast Set.ncard_iUnion_le_of_fintype pts
      _ ≤ ∑ U : S, c*(s*B)^θ*((u U:ℝ)^2+(T U)^β) := Finset.sum_le_sum fun U _ ↦ (per U).2
      _ ≤ c*(s*B)^θ*((v+k)*B^(d+θ)) := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,add_mul]; gcongr
      _ = _ := by rw [Real.mul_rpow ps.le pb.le, show d+ε = θ+(d+θ) by dsimp only [θ]; ring, Real.rpow_add pb θ]; ring
  let push (U : S) (W : Submodule K (Vec K 4)) := W.map (frameEmbedding (b U))
  let lines (U : S) := push U '' surfaceLines (P U)
  have num (U : S) : CardBound (lines U) H := by
    have bound := (regular U).2
    exact ⟨bound.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le bound.1)).trans bound.2⟩
  have rank (U : S) : ∀ W ∈ lines U, finrank K W = 2 := by
    rintro _ ⟨W,hw,rfl⟩
    exact (Submodule.equivMapOfInjective _ (frameEmbedding_injective (b U)) W).finrank_eq.symm.trans hw.1
  have lineBound : R^((m:ℝ)+θ)*(R+B^2) ≤ k'*B^(d+ε) := by
    have smallR : R ≤ A*B^2 := cap.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le unit (hq.trans (by norm_num : (1:ℝ) ≤ 2))).trans_eq (Real.rpow_two B))
      (zero_le_one.trans hA))
    have power := shortSection_cutoff_power unit (zero_le_one.trans hR) hA cap hq pm.le hθ.le linear.le
    rw [Real.rpow_two] at power
    calc
      _ ≤ R^((m:ℝ)+θ)*((A+1)*B^2) := by rw [add_mul,one_mul]; gcongr
      _ = (A+1)*(R^((m:ℝ)+θ)*B^2) := by ring
      _ ≤ (A+1)*(A^((m:ℝ)+θ)*B^(d+θ)) := by gcongr
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit
        (by dsimp only [θ]; linarith)) hk'.le
  have three := (off.union (short B R hB hR)).union (long B R hB hR (S : Set _) small lines num rank)
  apply (three.subset ?_).weaken
  · calc
      _ = c*s^θ*(v+k)*B^(d+ε)+(l+g)*(R^((m:ℝ)+θ)*(R+B^2)) := by ring
      _ ≤ _ := (add_le_add le_rfl (mul_le_mul_of_nonneg_left lineBound (by positivity : 0 ≤ l+g))).trans_eq (by ring)
  · rintro x ⟨⟨onF,U,dim,height,goodU,onU⟩,hx⟩
    let i : S := ⟨U,finite.mem_toFinset.mpr ⟨dim,height,goodU⟩⟩
    let p : linearPoints i.val := ⟨x,onU⟩
    by_cases away : framePoint (b i) p ∈ offSurfaceLines (P i)
    · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i,⟨onF,onU,away⟩,hx⟩))
    · change ¬∀ W ∈ surfaceLines (P i), framePoint (b i) p ∉ linearPoints W at away
      push Not at away
      obtain ⟨W,hw,inside⟩ := away
      have onW := (framePoint_mem_subspace (b i) p W).mp inside
      have mem : push i W ∈ lines i := Set.mem_image_of_mem (push i) hw
      by_cases low : planeHeight (push i W) ≤ R
      · exact Or.inl (Or.inr ⟨⟨push i W,rank i _ mem,low,onW⟩,hx⟩)
      · exact Or.inr ⟨⟨i,push i W,mem,lt_of_not_ge low,onW⟩,hx⟩

theorem goodShortSections_at_cutoff (pub : Claim.publishedCounting) (aux : Claim.surfaceAndConicCovers)
    (conics : Claim.residualConics) (lineEstimate : Claim.lineCount) (surfaceGeometry : Claim.ruledSurfaceGeometry)
    (K : Type) [Field K] [NumberField K] (m : ℕ)
    (dims : m+1 = 7 ∨ m+1 = 8 ∨ m+1 = 9) {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)) (B R : ℝ), geoForm 3 F → 2 ≤ B → 1 ≤ R →
      R ≤ A*B^((m+1-4:ℝ)/m) →
      CardBound (atHeight {x ∈ hypersurface F | ∃ U : Submodule K (Vec K (m+1)),
        finrank K U = 4 ∧ planeHeight U ≤ R ∧ ¬badSurfaceSection (geometric F) (baseSpace U) ∧
        x ∈ linearPoints U} B) (C*B^((m+1-2:ℝ)+ε)) :=
  goodShortSections_of_curves (projectiveCurvePointBounds_of_published pub) aux conics lineEstimate surfaceGeometry K m dims hA hε

end DimensionGrowth
