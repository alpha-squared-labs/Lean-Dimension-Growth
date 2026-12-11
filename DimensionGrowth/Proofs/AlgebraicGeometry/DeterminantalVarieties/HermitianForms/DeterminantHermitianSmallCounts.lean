/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianSingle

/-! Counts of invertible Hermitian matrices of sizes one and two
over the quadratic coefficient extension. Their transforms at zero
give the residual blocks after the nonzero ternary frequency pivots. -/

@[expose] public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

theorem hermitianSum_away {T : Type} [Fintype T] (x : T) :
    (∑ y : T,if y=x then (0:ℂ) else 1)=(Fintype.card T:ℂ)-1 := by
  have weight (y : T) : (if y=x then (0:ℂ) else 1)=1-(if y=x then 1 else 0) := by
    by_cases h : y=x <;> simp [h]
  simp_rw [weight,Finset.sum_sub_distrib]
  simp

def hermitianBinary (a b : k) (z : E) : Mat E 2 :=
  !![algebraMap k E a,hermitianConj k E z;z,algebraMap k E b]

theorem hermitianBinary_fixed (deg : finrank k E=2) (a b : k) (z : E) :
    hermitianAdjoint k (hermitianBinary a b z)=hermitianBinary a b z := by
  ext i j; fin_cases i <;> fin_cases j
  · exact (FiniteField.frobeniusAlgHom k E).commutes a
  · rfl
  · exact hermitianConj_involutive deg z
  · exact (FiniteField.frobeniusAlgHom k E).commutes b

def hermitianBinaryEquiv (deg : finrank k E=2) : (k × (E × k)) ≃ HermitianResidue k E 2 where
  toFun := fun ⟨a,z,b⟩ ↦ ⟨hermitianBinary a b z,hermitianBinary_fixed deg a b z⟩
  invFun := fun M ↦ (hermitianBaseProjection k E (M.val 0 0),M.val 1 0,hermitianBaseProjection k E (M.val 1 1))
  left_inv := by
    rintro ⟨a,z,b⟩
    exact Prod.ext (hermitianBaseProjection_algebraMap a) (Prod.ext rfl (hermitianBaseProjection_algebraMap b))
  right_inv := by
    intro M
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j
    · exact hermitianBaseProjection_fixed _ (congrFun (congrFun M.2 0) 0)
    · exact congrFun (congrFun M.2 0) 1
    · rfl
    · exact hermitianBaseProjection_fixed _ (congrFun (congrFun M.2 1) 1)

theorem hermitianBinary_det (deg : finrank k E=2) (a b : k) (z : E) :
    (hermitianBinary a b z).det=algebraMap k E (a*b-Algebra.norm k z) := by
  simp [hermitianBinary,Matrix.det_fin_two,hermitianConj_norm deg]

theorem hermitianDetFourier_oneZero (ψ : AddChar k ℂ) :
    hermitianDetFourier ψ (0:Mat E 1) 0 1=(Fintype.card k:ℂ)-1 := by
  let f : k ≃ HermitianResidue k E 1 := {
    toFun := fun x ↦ ⟨!![algebraMap k E x],by ext i j; fin_cases i; fin_cases j; exact (FiniteField.frobeniusAlgHom k E).commutes x⟩
    invFun := fun M ↦ hermitianBaseProjection k E (M.val 0 0)
    left_inv := fun _ ↦ hermitianBaseProjection_algebraMap _
    right_inv := fun M ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
      fin_cases i; fin_cases j; exact hermitianBaseProjection_fixed _ (congrFun (congrFun M.2 0) 0) }
  unfold hermitianDetFourier
  rw [←Equiv.sum_comp f]
  simp only [Matrix.det_fin_one,zero_mul,trace_zero,map_zero,AddChar.map_zero_eq_one,mul_one]
  change (∑ x : k,if algebraMap k E x=0 then (0:ℂ) else 1)=_
  simpa only [map_eq_zero] using hermitianSum_away (0:k)

theorem hermitianDetFourier_twoZero (deg : finrank k E=2) (ψ : AddChar k ℂ) :
    let q : ℂ := Fintype.card k
    hermitianDetFourier ψ (0:Mat E 2) 0 1=q^4-q^3+q^2-q := by
  intro q
  have size : (Fintype.card E:ℂ)=q^2 := by
    rw [Module.card_eq_pow_finrank (K:=k) (V:=E),deg,Nat.cast_pow]
  let f (a : k) := ∑ z : E,∑ b : k,if a*b-Algebra.norm k z=0 then (0:ℂ) else 1
  have zero : f 0=(q^2-1)*q := by
    let g (z : E) := ∑ b : k,if (0:k)*b-Algebra.norm k z=0 then (0:ℂ) else 1
    have z₀ : g 0=0 := by simp [g]
    have nonzero (z : E) (hz : z≠0) : g z=q := by simp [g,Algebra.norm_eq_zero_iff,hz,q]
    simpa [size,f,g] using hermitianSum_exceptZero g 0 q z₀ nonzero
  have rest (a : k) (ha : a≠0) : f a=q^2*(q-1) := by
    have fibre (z : E) : (∑ b : k,if a*b-Algebra.norm k z=0 then (0:ℂ) else 1)=q-1 := by
      have eq (b : k) : a*b-Algebra.norm k z=0 ↔ b=Algebra.norm k z/a := by
        rw [sub_eq_zero,eq_div_iff ha,mul_comm a]
      simpa only [eq,q] using hermitianSum_away (Algebra.norm k z/a)
    simp only [f,fibre,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,size]
  have count := hermitianSum_exceptZero f _ _ zero rest
  unfold hermitianDetFourier
  rw [←Equiv.sum_comp (hermitianBinaryEquiv deg),Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  change (∑ a : k,∑ z : E,∑ b : k,(if (hermitianBinary a b z).det=0 then (0:ℂ) else 1)*ψ _)=_
  simp only [zero_mul,trace_zero,map_zero,AddChar.map_zero_eq_one,mul_one,hermitianBinary_det deg,map_eq_zero]
  change (∑ a : k,f a)=_
  rw [count]
  dsimp only [q]; ring

end DimensionGrowth
