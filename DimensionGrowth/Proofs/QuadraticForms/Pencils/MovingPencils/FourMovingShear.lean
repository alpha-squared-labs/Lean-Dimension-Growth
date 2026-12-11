/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.FourMovingCrossFrame
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilResidualWeights
import Mathlib.LinearAlgebra.Projection

/-! Eliminate all quadratic terms containing the cross variable and
a residual variable, and its square, by two linear changes of basis. -/

public noncomputable section
open Module Matrix Submodule
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] {m s : ℕ}

theorem complementFrame (W D : Submodule k (Vec k m)) (inside : W≤D) (dim : finrank k W+s=finrank k D) :
    ∃ X : Vec k s →ₗ[k] Vec k m, Function.Injective X ∧ Disjoint X.range W ∧ X.range ⊔ W=D := by
  obtain ⟨V,comp⟩ := W.exists_isCompl
  let U := D ⊓ V
  have dis : Disjoint U W := comp.disjoint.symm.mono_left inf_le_right
  have cover : U ⊔ W=D := by
    apply le_antisymm (sup_le inf_le_left inside)
    intro x hx
    obtain ⟨w,hw,v,hv,eq⟩ := Submodule.mem_sup.mp (show x∈W ⊔ V from comp.sup_eq_top ▸ trivial)
    have vd : v∈D := by
      rw [← show x-w=v from eq ▸ add_sub_cancel_left w v]
      exact D.sub_mem hx (inside hw)
    exact Submodule.mem_sup.mpr ⟨v,⟨vd,hv⟩,w,hw,(add_comm _ _).trans eq⟩
  have dims := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [cover,dis.eq_bot,finrank_bot,add_zero] at dims
  have du : finrank k U=s := by omega
  let b := (finBasisOfFinrankEq k U du).equivFun.symm
  let X := U.subtype.comp b.toLinearMap
  have image : X.range=U := (LinearMap.range_comp_of_range_eq_top _ b.range).trans U.range_subtype
  exact ⟨X,U.subtype_injective.comp b.injective,image.symm ▸ dis,image.symm ▸ cover⟩

private def memberEntry (P : Pencil k m) (z : Vec k m) : Vec k m →ₗ[k] Vec k 2 :=
  LinearMap.pi fun i ↦ (dotProductEquiv k (Fin m) z).comp
    ((P.matrix (Pi.single i 1)).mulVecLin)

private theorem entryValue (P : Pencil k m) (z x : Vec k m) (t : Vec k 2) :
    memberEntry P z x ⬝ᵥ t=z ⬝ᵥ (P.matrix t) *ᵥ x := by
  rw [dotProduct,Fin.sum_univ_two]
  change (z ⬝ᵥ (P.matrix (Pi.single 0 1)) *ᵥ x)*t 0+(z ⬝ᵥ (P.matrix (Pi.single 1 1)) *ᵥ x)*t 1=_
  simp [matrix,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,mul_comm]

theorem crossImage_orthogonal (P : Pencil k m) (W A : Submodule k (Vec k m))
    (image : ∀ t : Vec k 2,t≠0 → W.map (P.matrix t).mulVecLin=A)
    (t : Vec k 2) (x y : Vec k m) (dx : x∈coordinateAnnihilator A) (wy : y∈W) :
    x ⬝ᵥ (P.matrix t) *ᵥ y=0 := by
  by_cases ht : t=0
  · simp [ht,matrix]
  exact (mem_coordinateAnnihilator A x).mp dx _ ((image t ht).le ⟨y,wy,rfl⟩)

/-- After changing a cross vector by W, and residual vectors by W,
the cross vector is isotropic and orthogonal to the entire residual
frame for both matrices. The new residual frame represents exactly
the same basis of D/W. -/
theorem shear_crossAndResidual [NeZero (2:k)] (P : Pencil k m) (W A : Submodule k (Vec k m))
    (image : ∀ t : Vec k 2,t≠0 → W.map (P.matrix t).mulVecLin=A) (inside : W≤coordinateAnnihilator A)
    (z : Vec k m) (out : z∉coordinateAnnihilator A) (L : Vec k 2 →ₗ[k] Vec k m) (inW : ∀ a,L a∈W)
    (pair : ∀ a t,2*(z ⬝ᵥ (P.matrix t) *ᵥ L a)=a ⬝ᵥ t)
    (X : Vec k s →ₗ[k] Vec k m) (inj : Function.Injective X) (dis : Disjoint X.range W)
    (total : X.range ⊔ W=coordinateAnnihilator A) :
    ∃ (z' : Vec k m) (X' : Vec k s →ₗ[k] Vec k m),
      z'∉coordinateAnnihilator A ∧ Function.Injective X' ∧ Disjoint X'.range W ∧ X'.range ⊔ W=coordinateAnnihilator A ∧
      (∀ a t,2*(z' ⬝ᵥ (P.matrix t) *ᵥ L a)=a ⬝ᵥ t) ∧ (∀ t,quad (P.matrix t) z'=0) ∧
      ∀ u t,z' ⬝ᵥ (P.matrix t) *ᵥ X' u=0 := by
  let h := -(memberEntry P z z)
  let Z := z+L h
  let f := -(2:k) • ((memberEntry P z).comp X)
  let X' := X+L.comp f
  let D := coordinateAnnihilator A
  have dx (u) : X u∈D := (show X.range≤coordinateAnnihilator A from total ▸ le_sup_left) (X.mem_range_self u)
  have next (u) : X' u=X u+L (f u) := rfl
  have dx' (u) : X' u∈D := D.add_mem (dx u) (inside (inW _))
  have only (u) (hu : X' u∈W) : X u=0 := by
    apply Submodule.disjoint_def.mp dis _ (X.mem_range_self u)
    exact (W.add_mem_iff_left (inW (f u))).mp hu
  have clean : Disjoint X'.range W := Submodule.disjoint_def.mpr (by
    rintro _ ⟨u,rfl⟩ hit
    have uz : u=0 := inj ((only u hit).trans X.map_zero.symm)
    rw [uz,map_zero])
  have same : X'.range ⊔ W=D := by
    apply le_antisymm (sup_le (by rintro _ ⟨u,rfl⟩; exact dx' u) inside)
    rw [←total]
    apply sup_le _ le_sup_right
    rintro _ ⟨u,rfl⟩
    exact Submodule.mem_sup.mpr ⟨X' u,X'.mem_range_self u,-L (f u),W.neg_mem (inW _),by rw [next]; abel⟩
  have ortho (t) (a) (y) (dy : y∈D) :
      L a ⬝ᵥ (P.matrix t) *ᵥ y=0 := ((P.sym₀.smul _).add (P.sym₁.smul _)).dotProduct_mulVec_comm.trans
        (P.crossImage_orthogonal W A image t y _ dy (inW a))
  have cross (t) (y) (dy : y∈D) : Z ⬝ᵥ (P.matrix t) *ᵥ y=z ⬝ᵥ (P.matrix t) *ᵥ y := by
    change (z+L h) ⬝ᵥ _=_
    rw [add_dotProduct,ortho t h y dy,add_zero]
  refine ⟨Z,X',fun hz ↦ out ((D.add_mem_iff_left (inside (inW h))).mp hz),?_,clean,same,?_,?_,?_⟩
  · apply LinearMap.ker_eq_bot.mp
    exact eq_bot_iff.mpr fun u hu ↦ inj ((only u ((LinearMap.mem_ker.mp hu).symm ▸ W.zero_mem)).trans X.map_zero.symm)
  · intro a t
    rw [cross t _ (inside (inW a)),pair]
  · intro t
    have eq := pair h t
    rw [show h= -(memberEntry P z z) from rfl,neg_dotProduct,entryValue] at eq
    change 2*(z ⬝ᵥ (P.matrix t) *ᵥ L h)= -(z ⬝ᵥ (P.matrix t) *ᵥ z) at eq
    have sym : (P.matrix t).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
    change (z+L h) ⬝ᵥ (P.matrix t) *ᵥ (z+L h)=0
    rw [add_dotProduct,mulVec_add,dotProduct_add,dotProduct_add,ortho t h _ (inside (inW h)),
      sym.dotProduct_mulVec_comm (x:=L h) (y:=z)]
    linear_combination eq
  · intro u t
    rw [cross t _ (dx' u),next,mulVec_add,dotProduct_add]
    have eq := pair (f u) t
    change 2*(z ⬝ᵥ (P.matrix t) *ᵥ L (f u))=(-(2:k) • memberEntry P z (X u)) ⬝ᵥ t at eq
    rw [smul_dotProduct,entryValue,smul_eq_mul] at eq
    apply (mul_left_cancel₀ (NeZero.ne (2:k)))
    linear_combination eq

end DimensionGrowth.Pencil
