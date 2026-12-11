/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalFibres
import Mathlib.FieldTheory.ChevalleyWarning

/-! A rank-three tangent matrix over the residue field admits a
nonradical isotropic vector on a complement to its kernel. -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

theorem nineRankThree_groundIsotropic {k : Type} [Field k] [Fintype k] (M : Mat k 6) (rk : M.rank=3) :
    ∃ x : Vec k 6,quad M x=0 ∧ M*ᵥx≠0 := by
  let f := M.mulVecLin
  obtain ⟨r,inverse⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let B := Module.finBasisOfFinrankEq k f.range ((finrank_range_mulVecLin M).trans rk)
  let A := r.comp B.equivFun.symm.toLinearMap
  let l (i : Fin 6) (E : Vec k 3 →ₗ[k] Vec k 6) := functionalPolynomial ((LinearMap.proj i).comp E)
  let P := ∑ i : Fin 6,l i A*l i (f.comp A)
  have hom : P.IsHomogeneous 2 := (homogeneousSubmodule (Fin 3) k 2).sum_mem (fun i _ ↦ (functionalPolynomial_hom _).mul (functionalPolynomial_hom _))
  have ev (v : Vec k 3) : eval v P=quad M (A v) := by
    simp only [P,l,map_sum,map_mul,eval_functionalPolynomial,LinearMap.comp_apply,LinearMap.proj_apply];rfl
  let Z := {v : Vec k 3 // eval v P=0}
  have dvd : ringChar k∣Nat.card Z := by
    simpa only [Nat.card_eq_fintype_card] using char_dvd_card_solutions (ringChar k) (f:=P)
      ((hom.totalDegree_le.trans_lt (by decide : 2<3)).trans_eq (Fintype.card_fin 3).symm)
  obtain ⟨z,nz⟩ : ∃ z : Z,z.val≠0 := by
    by_contra! only
    let : Unique Z := {default:=⟨0,by rw [ev,map_zero];exact zero_dotProduct _⟩,uniq:=fun z ↦ Subtype.ext (only z)}
    rw [Nat.card_unique] at dvd
    exact (CharP.char_is_prime k _).not_dvd_one dvd
  refine ⟨A z.val,(ev z.val).symm.trans z.property,?_⟩
  intro rad
  have eq : B.equivFun.symm z.val=0 := Subtype.ext (by
    have right := congrArg Subtype.val (DFunLike.congr_fun inverse (B.equivFun.symm z.val))
    exact right.symm.trans rad)
  exact nz (B.equivFun.symm.injective (eq.trans (map_zero _).symm))

end DimensionGrowth
