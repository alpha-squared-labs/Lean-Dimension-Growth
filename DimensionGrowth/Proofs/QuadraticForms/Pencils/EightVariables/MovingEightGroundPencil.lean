/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSixSpaceDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoPencilModel
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.FourMovingModel
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightPairCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes

/-! The six-space and its two normal directions give an actual tangent
pencil on the residue field. An adapted frame of this pencil recovers
the moving equation over that same field. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.MovingEightPair

theorem ground_tangent_pencil {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k 8) (hom : F.IsHomogeneous 3) (moving : movingEight (geometric F)) :
    ∃ (L : Vec k 6 →ₗ[k] Vec k 8) (N : Vec k 2 →ₗ[k] Vec k 8)
      (E : (Vec k 6 × Vec k 2) ≃ₗ[k] Vec k 8) (P : Pencil k 6),
      (∀ x t, E (x,t)=L x+N t) ∧
      (∀ x t,eval (E (x,t)) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) ∧
      (∀ t x,quad (P.matrix t) x=eval (L x) (polar F (N t))) ∧
      (∀ x∈baseSpace L.range,eval x (geometric F)=0) ∧
      ∀ S : Submodule (Alg k) (Vec (Alg k) 8), 6≤finrank (Alg k) S →
        (∀ x∈S,eval x (geometric F)=0) → S=baseSpace L.range := by
  obtain ⟨S,_,_,_,dim,van,unique⟩ := groundContainedSpace F moving
  let b := (finBasisOfFinrankEq k S (by omega : finrank k S=6)).equivFun.symm
  let L := S.subtype.comp b.toLinearMap
  have range : L.range=S := by
    rw [show L=S.subtype.comp b.toLinearMap from rfl,LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr b.surjective),Submodule.range_subtype]
  obtain ⟨N,E,split⟩ := codimensionTwoSpan_frame L (S.subtype_injective.comp b.injective) (by decide : 6+2=8)
  let ι := algebraMap k (Alg k)
  have ground (x) : eval (L x) F=0 := by
    apply ι.injective
    rw [map_zero,MvPolynomial.map_eval]
    exact van _ (Submodule.subset_span ⟨L x,(b x).property,rfl⟩)
  obtain ⟨P,form,tangent⟩ := codimensionTwoSpan_framedPencil hom L N E split ground
  refine ⟨L,N,E,P,split,form,tangent,range ▸ van,fun T high on ↦ ?_⟩
  exact range ▸ unique T (by omega) on

/-- In residue characteristic greater than three a cubic constant on all
translates along a vector has zero polynomial polar in that direction. -/
theorem vertex_of_cubic_translations {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) {v : Vec k n}
    (stable : ∀ x : Vec k n, ∀ a : k,eval (x+a • v) F=eval x F) : v∈vertex F := by
  change polar F v=0
  have origin : eval (0 : Vec k n) F=0 := by simpa using hom.eval_smul (0:k) (0:Vec k n)
  have value : eval v F=0 := by simpa only [one_smul,zero_add,origin] using stable 0 1
  apply (cubicPolar_homogeneous hom v).eq_zero_of_forall_eval_eq_zero_of_le_card
  · intro x
    have plus : eval (x+v) F=eval x F := by simpa using stable x 1
    have minus : eval (x-v) F=eval x F := by simpa [sub_eq_add_neg] using stable x (-1)
    have deriv := cubic_direction_difference hom x v
    rw [plus,minus,sub_self,value,zero_add,eq_comm,mul_eq_zero,or_iff_right (NeZero.ne (2:k))] at deriv
    exact (eval_polar_eq_dot_gradient F v x).trans deriv
  · rw [Cardinal.mk_fintype]
    exact_mod_cast Fintype.one_lt_card (α:=k)

theorem moving_of_ground_fourFrame {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (eff : effective F=8)
    (P : Pencil k 6) (model : P.hasModel F) (D : P.FourFrame) : movingEight F :=
  P.fourFrame_movingEight_of_nonzero model D
    (P.commonRadical_output_ne_zero_of_translations (fun h ↦ vertex_of_cubic_translations hom h) eff model D.v
      D.common D.nonzero)

end DimensionGrowth.MovingEightPair
