/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpaceNormalModel
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilIsotropicComponent
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilEffectivePresentation
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryAllHeights
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilMaximalSpace
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap

/-! When a six-variable tangent pencil contains a common isotropic
four-space, its quaternary normal form has a line of base points.
The residual cubic vanishes on that same line. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- Both the quadratic outputs and the residual cubic vanish on the
indicated vector two-plane in the four normal variables. -/
@[expose] def NormalForms.hasResidualBaseLine {k : Type} [Field k] {f : ℕ} (M : NormalForms k 4 f) : Prop :=
  ∃ U : Submodule k (Vec k 4), finrank k U=2 ∧ ∀ z∈U,M.mapValue z=0 ∧ eval z M.residual=0

theorem Pencil.isotropicFour_memberRank {k : Type} [Field k] [NeZero (2:k)] (P : Pencil k 6)
    (four : P.hasIsotropicFour) (t : Vec k 2) : (P.matrix t).rank≤4 := by
  obtain ⟨W,size,iso⟩ := four
  have lower := isotropicSpace_radical_dimension (P.matrix t) ((P.sym₀.smul _).add (P.sym₁.smul _)) W (iso t)
  have inside := Submodule.finrank_mono (inf_le_right : W ⊓ (P.matrix t).mulVecLin.ker≤(P.matrix t).mulVecLin.ker)
  have rank := (P.matrix t).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at rank
  have arith {w a c r : ℕ} (one : 2*w≤6+a) (le : a≤c) (sum : r+c=6) (dim : w=4) : r≤4 := by omega
  exact arith lower inside rank size

theorem normalFrame_baseLine {k : Type} [Field k] {n f : ℕ} {F : Poly k n}
    (M : NormalForms k 4 f) (L : Vec k n →ₗ[k] Vec k f × Vec k 4) (onto : Function.Surjective L)
    (values : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (S T : Submodule k (Vec k n)) (inside : S≤T) (size : finrank k S+2=finrank k T)
    (ker : ∀ x,(L x).2=0 ↔ x∈S) (van : ∀ x∈T,eval x F=0) :
    let U := (((LinearMap.snd k (Vec k f) (Vec k 4)).comp L).comp T.subtype).range
    finrank k U=2 ∧ ∀ z∈U,M.mapValue z=0 ∧ eval z M.residual=0 := by
  let D := ((LinearMap.snd k (Vec k f) (Vec k 4)).comp L).comp T.subtype
  have dz : D.ker=S.comap T.subtype := by ext v; exact ker _
  have dim := D.finrank_range_add_finrank_ker
  rw [dz,(Submodule.comapSubtypeEquivOfLe inside).finrank_eq] at dim
  refine ⟨by change finrank k D.range=2; omega,?_⟩
  rintro z ⟨v,rfl⟩
  have fibres (a : Vec k f) : dot a (M.mapValue (D v))+eval (D v) M.residual=0 := by
    obtain ⟨w,hw⟩ := onto (a,D v)
    have delta : w-v.val∈S := (ker _).mp (by rw [map_sub,Prod.snd_sub,hw]; exact sub_self _)
    have mem : w∈T := (sub_add_cancel w v.val) ▸ T.add_mem (inside delta) v.property
    have result := (values w).symm.trans (van w mem)
    rwa [hw] at result
  have c : eval (D v) M.residual=0 := by simpa [dot] using fibres 0
  refine ⟨funext fun i ↦ ?_,c⟩
  have h := fibres (Pi.single i 1)
  change Pi.single i 1 ⬝ᵥ M.mapValue (D v)+eval (D v) M.residual=0 at h
  simpa only [single_one_dotProduct,c,add_zero,Pi.zero_apply] using h

/-- In eight effective coordinates the common four-space is a singular
space inside the six-space contained in the cubic. In coordinates normal
to the four-space, the image of the six-space is the required base line. -/
theorem Pencil.isotropicFour_normalFrames {k : Type} [Field k] [CharZero k] {F : Poly k 8}
    (hom : F.IsHomogeneous 3) (eff : effective F=8) (P : Pencil k 6) (model : P.hasModel F)
    (four : P.hasIsotropicFour) :
    ∃ (R : Vec k 8 →ₗ[k] Vec k 6 × Vec k 2) (J : (Vec k 6 × Vec k 2) →ₗ[k] Vec k 8)
      (M : NormalForms k 4 4) (L : Vec k 8 →ₗ[k] Vec k 4 × Vec k 4) (U : Submodule k (Vec k 4)),
      (∀ z,R (J z)=z) ∧
      (∀ z,eval z F=quad (P.matrix (R z).2) (R z).1+
        dot (fun i ↦ eval (R z).2 (P.b i)) (R z).1+eval (R z).2 P.C) ∧
      Function.Surjective L ∧
      (∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual) ∧
      (∀ x,(L x).2=0 → ∃ w,x=J (w,0)) ∧ (∀ w,(L (J (w,0))).2∈U) ∧
      finrank k U=2 ∧ ∀ z∈U,M.mapValue z=0 ∧ eval z M.residual=0 := by
  obtain ⟨W,size,iso⟩ := four
  obtain ⟨R,onto,values⟩ := model
  obtain ⟨J,right⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let I := J.comp (LinearMap.inl k (Vec k 6) (Vec k 2))
  have lift (x : Vec k 6) : R (I x)=(x,0) := LinearMap.congr_fun right _
  have inj : Function.Injective I := fun x y h ↦ congrArg Prod.fst ((lift x).symm.trans ((congrArg R h).trans (lift y)))
  let S := W.map I
  let T := I.range
  have fourS : finrank k S=4 := (Submodule.equivMapOfInjective I inj W).finrank_eq.symm.trans size
  have sixT : finrank k T=6 := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun ..)
  have inside : S≤T := by rintro _ ⟨w,_,rfl⟩; exact LinearMap.mem_range_self I w
  have vanish (z) (hz : z∈T) : eval z F=0 := by
    obtain ⟨w,rfl⟩ := hz
    rw [values,lift]
    have zero {d : ℕ} {G : Poly k 2} (h : G.IsHomogeneous (d+1)) : eval 0 G=0 := by
      rw [eval_zero]; exact h.coeff_eq_zero (d:=0) (by simp)
    change quad (P.matrix 0) w+dot (fun i ↦ eval 0 (P.b i)) w+eval 0 P.C=0
    rw [zero P.cubic,show (fun i ↦ eval 0 (P.b i))=(0 : Vec k 6) from funext (fun i ↦ zero (P.bquad i))]
    simp [Pencil.matrix,quad,dot]
  have singular : (S : Set _) ⊆ singularCone F := by
    rintro z ⟨w,hw,rfl⟩
    refine ⟨vanish _ (LinearMap.mem_range_self I _),fun i ↦ ?_⟩
    let a : Vec k 8 := Pi.single i 1
    have polar := P.model_tangentPolar hom R values (congrArg Prod.snd (lift w)) a
    rw [lift,iso _ _ hw] at polar
    simpa [a,DimensionGrowth.polar,Pi.single_apply] using polar
  obtain ⟨f,M,L,ontoL,valL,kerL⟩ := singularSpace_normalFrame (t:=4) hom S (by omega) singular
  have form : M.hasModel F := ⟨L,ontoL,valL⟩
  have upper := LinearMap.finrank_le_finrank_of_surjective ontoL
  have lower := effective_le_presentation form
  rw [finrank_prod,finrank_fin_fun,finrank_fin_fun,finrank_fin_fun] at upper
  rw [finrank_prod,finrank_fin_fun,finrank_fin_fun,eff] at lower
  have num : f=4 := by omega
  subst f
  let D := (((LinearMap.snd k (Vec k 4) (Vec k 4)).comp L).comp T.subtype)
  refine ⟨R,J,M,L,D.range,fun z ↦ LinearMap.congr_fun right z,values,ontoL,valL,?_,?_,
    normalFrame_baseLine M L ontoL valL S T inside (by omega) kerL vanish⟩
  · intro x hx
    obtain ⟨w,_,hw⟩ := (kerL x).mp hx
    exact ⟨w,hw.symm⟩
  · intro w
    exact ⟨⟨I w,LinearMap.mem_range_self I w⟩,rfl⟩

/-- The marked normal frame yields a residual base line. -/
theorem Pencil.isotropicFour_normalBaseLine {k : Type} [Field k] [CharZero k] {F : Poly k 8}
    (hom : F.IsHomogeneous 3) (eff : effective F=8) (P : Pencil k 6) (model : P.hasModel F)
    (four : P.hasIsotropicFour) : ∃ M : NormalForms k 4 4, M.hasModel F ∧ M.hasResidualBaseLine := by
  obtain ⟨_,_,M,L,U,_,_,onto,values,_,_,two,van⟩ := P.isotropicFour_normalFrames hom eff model four
  exact ⟨M,⟨L,onto,values⟩,U,two,van⟩

/-- The same output system, base line, and residual vanishing hold for
the original geometric equation with any vertex over a characteristic-zero field. -/
theorem isotropicPencil_geomNormalBaseLine {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (geo : geoForm 3 F) (pencil : pencilCase F 6 Pencil.hasIsotropicFour) :
    geomNormal F 4 4 NormalForms.hasResidualBaseLine := by
  obtain ⟨G,pg,L,onto,values⟩ := (pencilCase_effectivePresentation 6 Pencil.hasIsotropicFour F).mp pencil
  obtain ⟨P,eff,model,fourRank,four⟩ := pg
  have hG := surjectiveQuotient_geoForm L onto geo values
  have form := P.isotropicFour_normalBaseLine (hG.1.map _) ((effective_baseChange G).trans eff) model four
  exact ((geomNormal_effectivePresentation NormalForms.hasResidualBaseLine F).mpr
    ⟨G,⟨eff,form⟩,L,onto,values⟩).2

end DimensionGrowth
