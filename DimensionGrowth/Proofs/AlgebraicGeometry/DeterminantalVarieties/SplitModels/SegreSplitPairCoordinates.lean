/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitRulingFrequency
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum

/-! The residue-field scalar sum in the split binary coordinates,
written on the actual open point set for an arbitrary displacement. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def segrePairOpen (p W : Vec k 4) (v : k × k × Vec k 4) : Prop :=
  ((segreFourValues v.2.2≠0 ∧ segreFourValues (v.2.2+p)≠0) ∧ v.1*v.2.1*(v.1+v.2.1)≠0) ∧
    v.1 • segreFourValues v.2.2+v.2.1 • segreFourValues (v.2.2+p)=W

def segrePairPhase (p d w : Vec k 4) (v : k × k × Vec k 4) : k :=
  v.2.1*dot d (segreFourValues (v.2.2+p))+dot w v.2.2

/-- The direction and frequency are in the actual eight coordinates
of any split residue frame. W uses the minus sign from orthogonality. -/
theorem segreSplit_scalarPiece_coordinates [Fintype k] {n : ℕ} (F : Poly k n)
    (e : Vec k n ≃ₗ[k] (Vec k 4 × Vec k 4)) (form : ∀ a x,eval (e.symm (a,x)) F=dot a (segreFourValues x))
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k n) :
    scalarPiece ψ F {x | segreFourValues (e x).2≠0} (fun _ _ a r ↦ a*r*(a+r)≠0) h l=
      (Fintype.card k:ℂ)^2 * ∑ v : k × k × Vec k 4,if segrePairOpen (e h).2 (-normalCovector e l) v then
        ψ (segrePairPhase (e h).2 (e h).1 (tangentCovector e l) v) else 0 := by
  let U := {x : Vec k 4 | segreFourValues x≠0}
  have orth := normalPair_sumCoordinatesOn F e U segreFourValues (fun _ ↦ (0:k))
    (fun a x ↦ (form a x).trans (add_zero _).symm) ψ nt h l
  let Q : ℂ := Fintype.card k
  have nz : Q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have eq : Q⁻¹^2*Q^4=Q^2 := by field_simp
  simp only [Fintype.sum_prod_type,segrePairOpen,segrePairPhase]
  convert orth using 1
  simp only [U,Set.mem_ofPred_eq,mul_zero,zero_add,add_zero,show (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^4=Q^2 from eq]
  congr 1
  apply Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

end DimensionGrowth
