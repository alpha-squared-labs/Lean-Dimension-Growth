/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.Differencing.OrdinaryMaskedCorrelation
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeDeletionAverage
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleZeroBox
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables

/-! The ordinary part of the finite difference on the physically masked
positive flag. All constants precede the box, the equation and the primes. -/

public noncomputable section
open MvPolynomial NumberField
open scoped SchwartzMap Classical
namespace DimensionGrowth

/-- The same finite weight realizes the original open and the ordinary
displacement average whenever the rank-at-most-two shifts satisfy the
codimension-five grid bound. -/
theorem fifthScale_ordinaryOpenCutoff (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n b d : ℕ) (hn : 5≤n)
    (basis : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z, w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1)
    (A a M : ℝ) (hA : 1≤A) (ha : 0≤a) (hM : 1≤M) :
    ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀, ∀ t : ℝ, 0<t → t^(Module.finrank ℚ K)=B →
      let L := B^(1/5:ℝ)
      let W := cutoffProduct (m:=n) basis u t
      (Function.support W).Finite → (∀ x, W x≠0 → ∀ i, integralWidth (x i:K) (A*B)) →
      ∀ (P Q : Ideal (𝓞 K)) (_small : P∈primeDyad K (B^(4/5:ℝ)))
        (big : Q∈primeDyad K (B^(6/5:ℝ))), Q≠P →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 → ∀ F : Poly (𝓞 K) n,
      let G := map (Ideal.Quotient.mk Q) F
      G.IsHomogeneous 3 →
      ∀ (H₀ : Submodule (Alg (𝓞 K ⧸ Q)) (Vec (Alg (𝓞 K ⧸ Q)) n)) (O : Set (Vec (Alg (𝓞 K ⧸ Q)) n)),
      admissibleOpen H₀ O b →
      let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk Q) ∘ x
      let S := {x | geomGrid O x}
      let rank := fun h ↦ (hessian (geometric G) (extendVec (algebraMap (𝓞 K ⧸ Q) (Alg (𝓞 K ⧸ Q))) (red h))).rank
      ∃ f : Vec (𝓞 K) n →₀ ℝ,
        (∀ x, f x=W x*(centered G S (red x)).re) ∧
        (∀ x∈f.support, ∀ i, integralWidth (x i:K) (A*B)) ∧
        (∀ x, |f x|≤|integralCentered F Q x|) ∧
        ∀ (V : Set (Vec (Alg (𝓞 K ⧸ Q)) n)) (D : Finset (Vec (𝓞 K) n)),
          (∀ h∈D, ∀ i, h i∈P ∧ integralWidth (h i:K) (M*B)) →
          (∀ h∈D, ¬geomGrid V (red h)) →
          (D.card:ℝ)≤a*L^n → ((D.filter (fun h ↦ rank h≤2)).card:ℝ)≤a*L^(n-5) →
          ∀ C₁ C₂ : ℝ, max 0 C₁+max 0 C₂≤M →
            fitsFifth (fun z ↦ if geomGrid V (front z) then 0 else scalarPiece ψ G S
              (fun _ _ s r ↦ s*r*(s+r)≠0) (front z) (back z)) C₁ b →
            fitsFifth (fun z ↦ if geomGrid V (front z) then 0 else scalarPiece ψ G Set.univ
              (fun _ _ s r ↦ r≠0 ∧ s = -r) (front z) (back z)) C₂ d →
            (∑ h∈D, |finiteShiftPair f f h|)/L^n ≤ C*B^((n:ℝ)-16/5) := by
  obtain ⟨C₁,T₁,pos₁,regular⟩ := fifthScale_ordinaryMaskedAverage budget K n b d basis w M hM
  obtain ⟨C₂,T₂,pos₂,deletion⟩ := oppositeDeleted_average K n b hn A a hA ha
  refine ⟨C₁+C₂,max T₁ T₂,add_nonneg pos₁ pos₂,?_⟩
  intro B large t ht vol L W finite outer P Q small big distinct
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ ψ nontriv F G hom H₀ O adm red S rank
  have width x (hit : W x≠0) : (fun i ↦ (x i:K))∈integralBox K n (A*B) :=
    ⟨fun i ↦ (outer x hit i).1,fun i ↦ (outer x hit i).2⟩
  obtain ⟨f,values,support,envelope,identity⟩ := finiteCutoff_openCentered basis u w hw t ht (A*B) finite width Q F S
  have samples x : f x=W x*(centered G S (red x)).re := by
    change f x=cutoffProduct basis u t x*(centered (map (Ideal.Quotient.mk Q) F) S ((Ideal.Quotient.mk Q) ∘ x)).re
    rw [values x,centered_reduction_re Q F S x]
    by_cases hx : (Ideal.Quotient.mk Q) ∘ x∈S <;> simp [hx]
  refine ⟨f,samples,fun x hx i ↦ ⟨(support x hx).1 i,(support x hx).2 i⟩,envelope,?_⟩
  intro V D shifts outside total few c₁ c₂ amp first second
  let E := {h | geomGrid V h}
  have main := regular B ((le_max_left ..).trans large) t ht vol P Q small big distinct ψ nontriv G S E f D
    shifts outside (fun h _ ↦ identity h) (max 0 c₁) (max 0 c₂) (le_max_left ..) (le_max_left ..) amp
    (first.monoConstant (le_max_right ..)) (second.monoConstant (le_max_right ..))
  have err := deletion B ((le_max_right ..).trans large) Q big G hom H₀ O adm D (shiftProduct basis w t ht)
    (fun h _ ↦ shiftProduct_cutoffEndpoints basis u w hw t ht (A*B) finite outer h) total few
  exact main.trans ((add_le_add le_rfl err).trans_eq (add_mul ..).symm)

end DimensionGrowth
