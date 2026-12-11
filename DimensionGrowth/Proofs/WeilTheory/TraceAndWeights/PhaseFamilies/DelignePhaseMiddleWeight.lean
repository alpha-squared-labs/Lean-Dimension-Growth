/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseGeometricInputs
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIFinalAssemblyAbsIrrCharNe
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LaumonFourierLineAbsIrrInputProof

/-! Stacks 03VH on the very Artin–Schreier representation used for the
middle cohomology in Deligne's smooth-leading-form estimate. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology
open DimensionGrowth.ArtinSchreierTwist.SchemeMonodromy DimensionGrowth.PhasePair
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (k : Type) [Field k] [Fintype k] (m ℓ : ℕ) [Fact ℓ.Prime] (θ : AddChar k ℚ_[ℓ])
local notation "A" => Poly k (m+1)
local notation "B₀" => parameterSite
local notation "z" => parameterBasepoint k (eval (fun _ : Fin (m+1) ↦ (0:k)))
local notation "U" => (B₀).obj (Spec (.of (A))) (schemeSizeBelow_spec_mvPolynomial k (B₀) (Fin (m+1)))
local notation "π" => Spec.algebraMap k (A)
local notation "a" => (FiniteField.card k (ringChar k)).choose
local notation "card" => (FiniteField.card k (ringChar k)).choose_spec.2
local instance : LocallyOfFiniteType (Spec.algebraMap k (Poly k (m+1))) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
local instance : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩

/-- For any polynomial in positive affine dimension the original middle
Frobenius has weights at most the dimension. No smoothness assumption enters. -/
theorem originalMiddleWeight_proved (aux : ℓ ≠ ringChar k) (ι : ℚ_[ℓ] →+* ℂ) (F : A) :
    originalMiddleWeight k m ℓ θ aux ι F := by
  let j := affineCompactification k (m+1)
  let fr := geometricFrobeniusFamily (π) (z)
  have hρ := phaseRepresentation_input F θ (z) fr (ringChar k)
  have : IsNoetherian (U).obj := inferInstanceAs (IsNoetherian (Spec (.of (A))))
  have : ConnectedSpace (U).obj := inferInstanceAs (ConnectedSpace (Spec (.of (A))))
  let := (affineSpacePhase_middleFinite (B₀) k ℓ θ (ringChar k) (a) (card) (m+1) (z) j F aux).1
  have weights := (LAdicSheaf.weightBound_of_absIrr' (B₀) ℓ laumonFourierLineAbsIrrInput'
    (Alg k) (ringChar k) (a) (card) aux (U) (π) j (z) (phaseRepresentation F θ (z)) hρ.1 hρ.2).1
  intro α root
  obtain ⟨w,le,val⟩ := weights ((m+1:ℕ):ℤ) ι α ((Polynomial.mem_roots
    ((LinearMap.charpoly_monic _).map ι).ne_zero).mp root)
  rw [val.norm_eq,← (card)]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Fintype.card_pos (α := k))
  exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by norm_num)

/-- The geometric input for an individual complex character now asks
only for finite local constancy on the smooth parameter open. -/
theorem phaseGeometricInputs_iff_residueLissity (d : ℕ) (F : A) (ψ : AddChar k ℂ) :
    phaseGeometricInputs k m d F ψ ↔
      ∃ ℓ : ℕ, ∃ pr : Fact ℓ.Prime, letI := pr
        ∃ (_ : ℓ ≠ ringChar k) (ι : ℚ_[ℓ] →+* ℂ) (θ : AddChar k ℚ_[ℓ]),
          ι.toMonoidHom.compAddChar θ = ψ ∧ residueFamilyLisse k m d ℓ θ := by
  constructor
  · rintro ⟨l,pr,aux,ι,χ,eq,loc,_⟩
    exact ⟨l,pr,aux,ι,χ,eq,loc⟩
  · rintro ⟨l,pr,aux,ι,χ,eq,loc⟩
    let := pr
    exact ⟨l,pr,aux,ι,χ,eq,loc,originalMiddleWeight_proved k m l χ aux ι F⟩

end DimensionGrowth.WeilDeformation
