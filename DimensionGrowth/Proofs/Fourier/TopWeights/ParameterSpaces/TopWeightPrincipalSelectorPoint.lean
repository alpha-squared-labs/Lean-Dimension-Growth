/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticMarkedTower
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightAffineResidueDegree

/-! Specialization of the single arithmetic graph selector at every field-valued
point of its principal parameter chart, with the original parameter coordinates. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra K E] [Algebra k E]
    [Algebra E (Alg k)] [Algebra K (Alg k)] [IsScalarTower K E (Alg k)] [IsScalarTower k E (Alg k)]
    [IsGalois E (Alg k)] {m n : ℕ} (A : Phase k m n) (I : Ideal (Poly K m)) (g : Poly K m)
    (T : OpenClosedCut (Spec (.of (Poly K (m+(n+2))))))
local notation "Ω" => Alg k
local notation "R" => Localization.Away (Ideal.Quotient.mk I g)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "shape" z:arg => graph (A.domain z) (A.value z) (A.unit z)
local notation "coord" a:arg => (principalPolynomialPointsEquiv I g a).val
local notation "T₀" => T.pull (sp (principalGraphCoordinateMap I g (n+2)))

/-- A selector known on the geometric principal open specializes to the
canonical signed graph already over the specified field of the parameter. -/
theorem principalGraphSelector_atParameter (desc : A.definedOver)
    (fibres : ∀ z ∈ principalParameterLocus (k:=k) I g,
      T.pull (sp (jointParameterEvaluation (K:=K) (n+2) z)) = canonicalSupportCut Ω (shape z) ((n+2)+1))
    (a : (R) →ₐ[K] E) :
    (T₀).pull (sp (MvPolynomial.map (σ:=Fin (n+2)) a.toRingHom)) =
      canonicalSupportCut E (shape (extendVec (algebraMap E Ω) (coord a))) ((n+2)+1) := by
  let j := IsScalarTower.toAlgHom K E Ω
  have mem : extendVec (algebraMap E Ω) (coord a) ∈ principalParameterLocus (k:=k) I g := by
    change extendVec j.toRingHom (coord a) ∈ _
    rw [← principalParameter_coordinates_comp I g a j]
    exact (principalPolynomialPointsEquiv I g (j.comp a)).property
  rw [principalGraphTree_fibre]
  exact arithmeticGraphSelector_fibreOverField A desc (coord a) T (fibres _ mem)

end DimensionGrowth.Deligne
