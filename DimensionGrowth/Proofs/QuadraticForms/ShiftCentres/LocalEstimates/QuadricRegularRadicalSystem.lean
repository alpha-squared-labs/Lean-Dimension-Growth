/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularCentreRadical
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryQuadricResidueLevels
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularFactorCompatibility

/-! The radical outputs at a regular centre form an injective system
of ternary quadrics. Two compatible normal coordinates lie in the same
affine level of this system after translation by the scalar barycentre. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {N : ℕ}

def quadricRadicalOutputMap (M : Mat k N) (B : Fin N → Poly k 3) :
    M.mulVecLin.ker →ₗ[k] Poly k 3 := (Fintype.linearCombination k B).domRestrict M.mulVecLin.ker

theorem quadricRadicalOutput_eval (M : Mat k N) (B : Fin N → Poly k 3) (a : M.mulVecLin.ker) (t : Vec k 3) :
    eval t (quadricRadicalOutputMap M B a)=a.val ⬝ᵥ quadricZeroCentreOutputs B t := by
  change eval t (∑ i,a.val i • B i)=_
  simp only [map_sum,smul_eq_C_mul,map_mul,eval_C,dotProduct,quadricZeroCentreOutputs]

theorem quadricRadicalOutput_homogeneous (M : Mat k N) (B : Fin N → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (P : Poly k 3) (hp : P∈(quadricRadicalOutputMap M B).range) :
    P.IsHomogeneous 2 := by
  obtain ⟨a,rfl⟩ := hp
  change (∑ i,a.val i • B i).IsHomogeneous 2
  exact IsHomogeneous.sum _ _ _ fun i _ ↦ (homogeneousSubmodule (Fin 3) k 2).smul_mem _ (bh i)

theorem quadricRadicalOutput_finrank (M : Mat k N) (B : Fin N → Poly k 3)
    (essential : quadricZeroCentreTangentEssential M B) :
    finrank k (quadricRadicalOutputMap M B).range+M.rank=N := by
  have inj : Function.Injective (quadricRadicalOutputMap M B) := by
    apply LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr ?_
    intro a ha
    apply Subtype.ext
    apply essential a.val a.property
    intro t
    exact (quadricRadicalOutput_eval M B a t).symm.trans ((congrArg (eval t) ha).trans (map_zero _))
  rw [LinearMap.finrank_range_of_inj inj,add_comm,←finrank_range_mulVecLin,LinearMap.finrank_range_add_finrank_ker,finrank_fin_fun]

private theorem quadratic_average [NeZero (2:k)] (P : Poly k 3) (hom : P.IsHomogeneous 2)
    (t p : Vec k 3) (b r : k) (den : b+r≠0) :
    b*eval t P+r*eval (t+p) P=(b+r)*eval (t+(r/(b+r)) • p) P+(b*r/(b+r))*eval p P := by
  obtain ⟨Q⟩ := quadraticPolar_exists hom
  have eq : b*Q.form t t+r*Q.form (t+p) (t+p) =
      (b+r)*Q.form (t+(r/(b+r)) • p) (t+(r/(b+r)) • p)+(b*r/(b+r))*Q.form p p := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,Q.symm.eq p t]
    field_simp [den]
    ring
  simp only [Q.diagonal] at eq
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination eq

theorem quadricRegularRadical_compatibility [NeZero (2:k)]
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (d v : Vec k N) (p t : Vec k 3) (b r : k) (den : b+r≠0)
    (hit : quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range) (c : M.mulVecLin.ker) :
    let P := quadricRadicalOutputMap M B c
    c.val ⬝ᵥ v+(b+r)*eval (t+(r/(b+r)) • p) P+(b*r/(b+r))*eval p P=0 := by
  intro P
  obtain ⟨x,hx⟩ := hit
  have kill (x : Vec k N) : c.val ⬝ᵥ M *ᵥ x=0 := by
    rw [sym.dotProduct_mulVec_comm (x:=c.val) (y:=x),show M *ᵥ c.val=0 from c.property,dotProduct_zero]
  have z : c.val ⬝ᵥ quadricCentreFrequency M B d v t p b r=0 := hx ▸ kill x
  simp only [quadricCentreFrequency,dotProduct_add,dotProduct_smul,smul_eq_mul,kill,mul_zero,add_zero] at z
  rw [←quadricRadicalOutput_eval,←quadricRadicalOutput_eval,add_assoc,quadratic_average _ (quadricRadicalOutput_homogeneous M B bh P ⟨c,rfl⟩) t p b r den] at z
  linear_combination z

end DimensionGrowth
