/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeSingletons
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneCubicDirectionBox
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeDirectionFrame
import Mathlib.Tactic

/-! Exact endpoint. Adapted from ConeDirectionFrame. -/
@[expose] public noncomputable section
open Filter NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpCut

open Module Matrix
variable {K : Type} [Field K] [NumberField K]
theorem single (good : Claim.goodReduction) (K : Type) [Field K] [NumberField K]
    {A : ℝ} (frame : smallWeightDirectionFrame K A) :
    smallWeightSingletonEstimate K A 0 := by
  classical
  obtain ⟨E,C₀,hE,hC₀,selectFrame⟩ := frame
  obtain ⟨C,hC,count⟩ := smoothCubic_directionBox good K E C₀ hE hC₀
  refine ⟨C,hC,?_⟩
  intro g v B f hB deg top coeff translated weight height span
  obtain ⟨L,F,s,W,ns,eq,size,pos,width,represent⟩ :=
    selectFrame g v B hB deg top coeff translated weight height span
  let ι := algebraMap (𝓞 K) K
  let G := homogeneousComponent 3 f
  have df : f.totalDegree = 3 := by
    simpa only [f,totalDegree,support_map_of_injective g RingOfIntegers.coe_injective] using deg
  have smooth : singularCone (geometric G) ⊆ {0} := by simpa only [G,smoothTop,atInfinity,df] using top
  obtain ⟨hom,irr,reg⟩ := smoothCubic_frame (homogeneousComponent_mem 3 f) smooth L ns
  rw [← eq] at hom irr reg
  have hF : F.IsHomogeneous 3 := by
    intro d hd
    apply hom (d := d)
    rw [coeff_map]
    exact (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hd
  let Z := coneSingletonPoints f v B
  have fin : Z.Finite := (zeroBox_finite f B (by linarith)).subset fun x hx ↦ hx.1
  let := fin.fintype
  let dir := framedSingletonDirection (f := f) (v := v) (B := B) L
  let S := Finset.univ.image dir
  have reaches (p : S) : ∃ x : Z, dir x = p.val := by
    obtain ⟨x,_,eq⟩ := Finset.mem_image.mp p.property
    exact ⟨x,eq⟩
  choose x lands using reaches
  have lift (p : S) : ∃ b : Kˣ, (b:K) • L.symm ((x p).val-v) = p.val.rep := by
    obtain ⟨b,hb⟩ := Projectivization.exists_smul_eq_mk_rep K (L.symm ((x p).val-v))
      (L.symm.map_ne_zero_iff.mpr (sub_ne_zero.mpr (x p).property.2.1))
    exact ⟨b,hb.trans (congrArg Projectivization.rep (lands p))⟩
  have on (p : S) : p.val ∈ hypersurface (MvPolynomial.map ι F) := by
    obtain ⟨b,hb⟩ := lift p
    change eval p.val.rep _ = 0
    rw [← hb,hom.eval_smul,eq,smul_eq_C_mul,map_mul,eval_C,eval_linearPullback,LinearEquiv.coe_toLinearMap,L.apply_symm_apply,
      ← translated,(x p).property.1.2,mul_zero,mul_zero]
  have reps (p : S) : ∃ z : Vec (𝓞 K) 3, (∃ a : K, a ≠ 0 ∧ ι ∘ z = a • p.val.rep) ∧
      ∀ i, integralWidth (z i : K) (W i) := by
    obtain ⟨b,hb⟩ := lift p
    obtain ⟨z,a,na,hz,hs⟩ := represent (x p).val (x p).property
    refine ⟨z,⟨a/(b:K),div_ne_zero na b.ne_zero,?_⟩,hs⟩
    rw [← hb,smul_smul,div_mul_cancel₀ _ b.ne_zero]
    exact hz
  have num := count B hB F W hF irr reg size pos width S on reps
  have same : S.card = Z.ncard := by
    rw [show S = Finset.univ.image dir from rfl,Finset.card_image_of_injective _
      (framedSingletonDirection_injective L),Finset.card_univ,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  rw [same] at num
  exact ⟨fin,num.trans (mul_le_mul_of_nonneg_left ((Real.rpow_one B).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))) hC.le)⟩

end DimensionGrowth.SharpCut
