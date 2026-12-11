/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticSubquotient
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-! Real companions for the middle term of an equivariant exact pair.
Incoming and outgoing maps may both have nontrivial kernel. This is the
form of dévissage used by localization and Leray on a lisse stratum. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {ℓ : ℕ} [Fact ℓ.Prime]
local notation "K" => ℚ_[ℓ]

/-- The invariant image of an arithmetic intertwiner has a continuous
representation, a surjective map from its source and an injection into
its target, all on the same group. -/
theorem continuousArithmeticImage {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {a b : ℕ} (ρ : G →* GL (Fin a) (K)) (σ : G →* GL (Fin b) (K)) (ct : Continuous σ)
    (T : Matrix (Fin b) (Fin a) (K)) (comm : ∀ g, T * (ρ g).val = (σ g).val * T) :
    ∃ (r : ℕ) (ξ : G →* GL (Fin r) (K)) (I : Matrix (Fin b) (Fin r) (K)) (Q : Matrix (Fin r) (Fin a) (K)),
      Continuous ξ ∧ Function.Injective I.mulVec ∧ Function.Surjective Q.mulVec ∧ I*Q = T ∧
      (∀ g, I * (ξ g).val = (σ g).val * I) ∧ ∀ g, Q * (ρ g).val = (ξ g).val * Q := by
  let W := T.mulVecLin.range
  let e := (Module.finBasis (K) W).equivFun
  let inc := W.subtype.comp e.symm.toLinearMap
  let pr := e.toLinearMap.comp T.mulVecLin.rangeRestrict
  let I := inc.toMatrix'
  let Q := pr.toMatrix'
  have hi : Function.Injective I.mulVec := by
    change Function.Injective I.mulVecLin
    rw [LinearMap.mulVecLin_toMatrix']
    exact Subtype.val_injective.comp e.symm.injective
  have hq : Function.Surjective Q.mulVec := by
    change Function.Surjective Q.mulVecLin
    rw [LinearMap.mulVecLin_toMatrix']
    exact e.surjective.comp (fun ⟨_,v,h⟩ ↦ ⟨v,Subtype.ext h⟩)
  have factor : I * Q = T := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul,LinearMap.mulVecLin_toMatrix',LinearMap.mulVecLin_toMatrix']
    exact LinearMap.ext fun v ↦ congrArg Subtype.val (e.symm_apply_apply (T.mulVecLin.rangeRestrict v))
  obtain ⟨ll,left⟩ := I.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let L := ll.toMatrix'
  have li : L * I = 1 := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul,LinearMap.mulVecLin_toMatrix',left,Matrix.mulVecLin_one]
  obtain ⟨rr,right⟩ := Q.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  let R := rr.toMatrix'
  have qr : Q * R = 1 := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul,LinearMap.mulVecLin_toMatrix' rr,right,Matrix.mulVecLin_one]
  have move (g : G) : (I*Q) * (ρ g).val = (σ g).val * (I*Q) := by rw [factor,comm]
  let M (g : G) := L * (σ g).val * I
  have movQ (g : G) : Q * (ρ g).val = M g * Q := by
    have h := congrArg (L * ·) (move g)
    simpa only [M,←Matrix.mul_assoc,li,Matrix.one_mul] using h
  have movI (g : G) : I * M g = (σ g).val * I := by
    have h : (I * M g) * Q = ((σ g).val * I) * Q := by
      rw [Matrix.mul_assoc,←movQ,←Matrix.mul_assoc,move,Matrix.mul_assoc]
    have h' := congrArg (· * R) h
    simpa only [Matrix.mul_assoc,qr,Matrix.mul_one] using h'
  let J : G →* Matrix _ _ (K) :=
    { toFun := M
      map_one' := by simp only [M,map_one,Units.val_one,Matrix.mul_one,li]
      map_mul' := fun g h ↦ by
        change L * (σ (g*h)).val * I = L * (σ g).val * I * M h
        rw [map_mul,Units.val_mul,Matrix.mul_assoc (L * _) I, movI]
        simp only [Matrix.mul_assoc] }
  have cv : Continuous (fun g ↦ (J.toHomUnits g).val) :=
    (continuous_const.matrix_mul (Units.continuous_val.comp ct)).matrix_mul continuous_const
  exact ⟨_,J.toHomUnits,I,Q,Units.continuous_iff.mpr ⟨cv,by
    simpa only [Function.comp_def,map_inv] using cv.comp continuous_inv⟩,hi,hq,factor,movI,movQ⟩

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}} [ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint X) (ι : ℚ_[ℓ] →+* ℂ)
local notation "Γ" => EtaleFundamentalGroup X x
local notation "Fr" y:arg => geometricFrobeniusFamily f x (y)

/-- Realizable global factors of the closed-point characteristic polynomials
give a realizable extension, regardless of its extension class. -/
theorem arithmeticRealizable_of_frobeniusFactors {a b c : ℕ}
    (ρ : Γ →* GL (Fin a) (K)) (σ : Γ →* GL (Fin b) (K)) (τ : Γ →* GL (Fin c) (K))
    (factor : ∀ y : closedPoints X, (σ (Fr y)).val.charpoly = (ρ (Fr y)).val.charpoly * (τ (Fr y)).val.charpoly)
    (rA : IsIotaRealizable f x ι ρ) (rC : IsIotaRealizable f x ι τ) : IsIotaRealizable f x ι σ := by
  obtain ⟨a',ρ',cρ,hρ⟩ := rA
  obtain ⟨c',τ',cτ,hτ⟩ := rC
  refine ⟨a'+c',sumRep ρ' τ',continuous_sumRep cρ cτ,fun y j ↦ ?_⟩
  rw [factor,sumRep_val,charpoly_sumSplitting_blockDiag,mul_mul_mul_comm,Polynomial.coeff_mul,map_sum]
  apply Complex.ofRealHom.range.sum_mem
  intro ij _
  rw [map_mul]
  exact Complex.ofRealHom.range.mul_mem (hρ y _) (hτ y _)

/-- Realizability passes from the ends to the middle of any sequence
exact at the middle. Both adjoining images are constructed as continuous
representations on the original group. -/
theorem arithmeticRealizable_of_exact {a b c : ℕ} (ρ : Γ →* GL (Fin a) (K)) (cr : Continuous ρ)
    (σ : Γ →* GL (Fin b) (K)) (cs : Continuous σ) (τ : Γ →* GL (Fin c) (K)) (ct : Continuous τ)
    (T : Matrix (Fin b) (Fin a) (K)) (U : Matrix (Fin c) (Fin b) (K))
    (t : ∀ g, T * (ρ g).val = (σ g).val * T) (u : ∀ g, U * (σ g).val = (τ g).val * U)
    (seq : Function.Exact T.mulVec U.mulVec)
    (rA : IsIotaRealizable f x ι ρ) (rC : IsIotaRealizable f x ι τ) : IsIotaRealizable f x ι σ := by
  obtain ⟨_,A,I,Q,cA,iI,qQ,fT,tI,tQ⟩ := continuousArithmeticImage ρ σ cs T t
  obtain ⟨_,C,J,P,cC,iJ,qP,fU,tJ,tP⟩ := continuousArithmeticImage σ τ ct U u
  have exactIP : Function.Exact I.mulVec P.mulVec := by
    intro v
    constructor
    · intro hp
      have hu : U *ᵥ v = 0 := by rw [←fU,←Matrix.mulVec_mulVec,hp,Matrix.mulVec_zero]
      obtain ⟨z,rfl⟩ := (seq v).mp hu
      exact ⟨Q *ᵥ z,by rw [Matrix.mulVec_mulVec,fT]⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨z,rfl⟩ := qQ z
      rw [Matrix.mulVec_mulVec (M:=I) (N:=Q),fT]
      apply iJ
      rw [Matrix.mulVec_mulVec,fU,Matrix.mulVec_zero]
      exact (seq _).mpr ⟨z,rfl⟩
  apply arithmeticRealizable_of_frobeniusFactors f x ι A σ C _
    (arithmeticRealizable_of_quotient f x ι ρ cr A Q tQ qQ rA)
    (arithmeticRealizable_of_subrepresentation f x ι τ ct C J tJ iJ rC)
  intro y
  rw [←Matrix.charpoly_mulVecLin,←Matrix.charpoly_mulVecLin,←Matrix.charpoly_mulVecLin]
  exact LinearMap.charpoly_eq_mul_of_exact (i:=I.mulVecLin) (π:=P.mulVecLin) iI qP exactIP
    (by rw [←Matrix.mulVecLin_mul,←Matrix.mulVecLin_mul,tI])
    (by rw [←Matrix.mulVecLin_mul,←Matrix.mulVecLin_mul,tP])

end DimensionGrowth
