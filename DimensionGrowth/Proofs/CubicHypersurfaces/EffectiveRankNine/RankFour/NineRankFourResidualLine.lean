/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourScalarLocus
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! Outside the common-factor plane, the common zero locus of two
independent ternary quadrics is exactly one ground vector line. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineRankFour

variable {k : Type} [Field k]

theorem residualLine (V : Submodule k (Poly k 3)) (dim : finrank k V=2)
    (quad : ∀ P∈V,P.IsHomogeneous 2) (L : Poly k 3) (lin : L.IsHomogeneous 1) (nz : L≠0)
    (div : ∀ P∈V,L∣P) : ∃ W : Submodule k (Vec k 3),finrank k W=1 ∧ ∀ t : Vec k 3,
      (∀ P∈V,eval t P=0) ↔ eval t L=0 ∨ t∈W := by
  let T := (LinearMap.mulLeft k L).comp (Fintype.linearCombination k (X : Fin 3 → Poly k 3))
  have form (v : Vec k 3) : T v=L*linForm v := by simp [T,Fintype.linearCombination_apply,linForm,smul_eq_C_mul,Finset.mul_sum]
  have ev (v t : Vec k 3) : eval t (T v)=eval t L*(v ⬝ᵥ t) := by rw [form,map_mul];simp [linForm,dotProduct]
  let D := V.comap T
  have all : D.map T=V := Submodule.map_comap_eq_self (by
    intro P hp
    obtain ⟨c,eq⟩ := div P hp
    have top := congrArg (homogeneousComponent 2) (eq.trans (mul_comm ..))
    rw [homogeneousComponent_eq_self (quad P hp),component_mul_form lin] at top
    obtain ⟨v,hv⟩ := homogeneous_one (homogeneousComponent_mem (R:=k) 1 c)
    refine ⟨v,?_⟩
    rw [form,←hv]
    simpa only [ite_eq_left (by decide : 1≤2),Nat.reduceSub,mul_comm L] using top.symm)
  have inj : Function.Injective T := by
    intro x y eq
    have same := mul_left_cancel₀ nz ((form x).symm.trans (eq.trans (form y)))
    funext i
    have h := congrArg (eval (Pi.single i (1:k))) same
    have val (v : Vec k 3) : eval (Pi.single i (1:k)) (linForm v)=v i := by
      rw [show eval (Pi.single i (1:k)) (linForm v)=v ⬝ᵥ Pi.single i (1:k) by simp [linForm,dotProduct],dotProduct_single_one]
    simpa only [val] using h
  have rd := (Submodule.equivMapOfInjective T inj D).finrank_eq
  rw [all,dim] at rd
  have rank : finrank k D+finrank k (coordinateAnnihilator D)=3 := coordinateAnnihilator_rank D
  rw [rd] at rank
  refine ⟨coordinateAnnihilator D,Nat.add_left_cancel (show 2+finrank k (coordinateAnnihilator D)=2+1 from rank),?_⟩
  intro t
  rw [mem_coordinateAnnihilator]
  constructor
  · intro zero
    by_cases h : eval t L=0
    · exact Or.inl h
    · exact Or.inr fun v hv ↦ (dotProduct_comm t v).trans ((mul_eq_zero.mp ((ev v t).symm.trans (zero _ hv))).resolve_left h)
  · intro h P hP
    obtain ⟨v,hv,rfl⟩ : P∈D.map T := all.symm ▸ hP
    rw [ev]
    exact mul_eq_zero.mpr (h.imp_right fun orth ↦ (dotProduct_comm v t).trans (orth v hv))

end DimensionGrowth.NineRankFour
