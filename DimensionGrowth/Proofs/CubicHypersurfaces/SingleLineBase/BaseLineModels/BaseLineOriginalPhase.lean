/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineZeroPhaseSum

/-! The two original scalar variables and the normal endpoint equation
on the exceptional centre plane of `Claim.descendedSingularPlane`. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

/-- For a nonopposite original pair the sum and ratio determine both
scalars. The original second endpoint and its residual phase are evaluated
before either scalar is summed. -/
theorem baseLine_originalEndpointPhase (A : Vec k 7 →ₗ[k] Vec k 6) (G : Poly k 4) (p : Vec k 4)
    (base : A (baseLineQuadraticValue p)=0) (c : Vec k 6) (l : Vec k 4)
    (b r : k) (regular : b*r*(b+r)≠0) (z : Vec k 2) :
    let σ := b+r
    let ρ := r/σ
    let T := baseLineCoordinates k z
    let x := T-ρ • p
    let H := fun t ↦ A (baseLineQuadraticValue t)
    ρ≠0 ∧ ρ≠1 ∧ b=σ*(1-ρ) ∧ r=σ*ρ ∧
      b • H x+r • H (x+p)=0 ∧
      b*eval x G+r*(dot c (H (x+p))+eval (x+p) G)+dot l x =
        dot l x+σ*eval ![z 0,z 1,ρ] (baseLineEndpointPhase G p (A.comp (baseLineMixedMap p)) c) := by
  intro σ ρ T x H
  have nσ : σ≠0 := right_ne_zero_of_mul regular
  have nr := right_ne_zero_of_mul (left_ne_zero_of_mul regular)
  have nb := left_ne_zero_of_mul (left_ne_zero_of_mul regular)
  have sr : σ*ρ=r := by dsimp only [ρ];field_simp
  have sb : σ*(1-ρ)=b := by rw [mul_sub,mul_one,sr];dsimp only [σ];ring
  have first : x=T+(-ρ) • p := by rw [neg_smul,←sub_eq_add_neg]
  have second : x+p=T+(1-ρ) • p := by rw [sub_smul,one_smul];dsimp only [x];abel
  have h₁ : H x= -ρ • A (baseLineMixedMap p z) := first ▸ baseLineQuotient_translatedValue A p base z (-ρ)
  have h₂ : H (x+p)=(1-ρ) • A (baseLineMixedMap p z) := second ▸ baseLineQuotient_translatedValue A p base z (1-ρ)
  refine ⟨div_ne_zero nr nσ,fun one ↦ nb (by simpa [one] using sb.symm),sb.symm,sr.symm,?_,?_⟩
  · rw [h₁,h₂,smul_smul,smul_smul,←add_smul,show b*(-ρ)+r*(1-ρ)=0 by rw [←sb,←sr];ring,zero_smul]
  · let w : Vec k 3 := ![z 0,z 1,ρ]
    have plane : baseLinePhasePlane k w=z := by funext i;fin_cases i <;> rfl
    have eq := baseLineEndpointPhase_eval G p (A.comp (baseLineMixedMap p)) c w
    rw [plane,show w 2=ρ from rfl] at eq
    change eval w (baseLineEndpointPhase G p (A.comp (baseLineMixedMap p)) c)=
      (1-ρ)*eval x G+ρ*eval (T+(1-ρ) • p) G+ρ*(1-ρ)*dot c (A (baseLineMixedMap p z)) at eq
    rw [←second] at eq
    rw [eq,h₂,show dot c ((1-ρ) • A (baseLineMixedMap p z))=(1-ρ)*dot c (A (baseLineMixedMap p z)) from
      dotProduct_smul ..]
    rw [←sb,←sr]
    ring

end DimensionGrowth
