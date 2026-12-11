/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorFibre
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBlockComparison

/-! Specialization over the field of the geometric parameters themselves.
Inputs on this affine space need not descend to the finite field defining
the additive character. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (Ω : Type) [Field Ω] [Algebra k Ω] (m : ℕ)
    (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "V" => MvPolynomial (Fin m) Ω
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
local notation "π" => fourierVectorBase Ω m
local notation "P" f:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "T" s:arg => affineFourierTwist k Λ ψ B o s
local notation "Cpt" f:arg j:arg => derivedLowerShriek.{0,0} f j Λ
local notation "G" => blockIntegrand k Ω m Λ ψ B o
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor _ i
local notation "D" => DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (V))))
variable (j : CompactificationOf (Over.mk (blockProjection Ω m)))
    (jc : CompactificationOf (Over.mk (fourierVectorBase Ω m)))
local notation "U" => (G) ⋙ Cpt (blockProjection Ω m) j

/-- The normalized polynomial Fourier transform on the vector space over
the parameter field, with character sheaf pulled back from k. -/
@[expose] def relativeVectorTransform := (U) ⋙ shiftFunctor _ (m : ℤ)

local notation "F" => relativeVectorTransform k Ω m Λ ψ B o j
variable (w : Fin m → Ω)
local notation "point" => sp (MvPolynomial.aeval w : (V) →ₐ[Ω] Ω)
local notation "phase" => frequencyLinearForm w

/-- Evaluation at a frequency in the parameter field leaves the original
input on its own vector space and tensors it with the evaluated character. -/
def relativeFrequency_integral (K : D) :
    (P (point)).obj ((U).obj K) ≅ (Cpt (π) jc).obj ((T (phase)).obj K) := by
  let d := MvPolynomial.mapAlgHom (σ := Fin m) (IsScalarTower.toAlgHom k Ω Ω)
  have eq : (sp d) = 𝟙 (Spec (.of (V))) := by
    rw [← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext <;> intro v <;> simp [d]
  let l : (P (sp d)).obj K ≅ K := eqToIso (congrArg (fun f => (P f).obj K) eq) ≪≫
    (etaleModuleDerivedInverseImagePlusIdIso Λ _).app K
  let sq := frequencyFibre_square k (A := Ω) w
  have : LocallyOfFiniteType (π) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  let change := isoOfIsTorsionPlusι (derivedLowerShriekCompactificationIso (π) (j.baseChange sq) jc Λ)
  exact frequencyFibre_compact k w Λ ψ B o j K ≪≫ change.app _ ≪≫ (Cpt (π) jc).mapIso ((T (phase)).mapIso l)

/-- The geometric degree i stalk of the relative normalized transform,
including the normalizing shift m. -/
def relativeFrequency_stalk [IsSepClosed Ω] (K : D) (i : ℤ) :
    (etaleModuleGlobalSections.{0,0} Λ (Spec (.of Ω))).obj ((I (point)).obj ((H i).obj ((F).obj K))) ≅
      (H ((m:ℤ)+i)).obj ((compactlySupportedCohomology.{0,0} Ω (π) jc Λ).obj ((T (phase)).obj K)) := by
  let Γ := etaleModuleGlobalSections.{0,0} Λ (Spec (.of Ω))
  let n := (m:ℤ)+i
  let shift := ((H 0).shiftIso (m:ℤ) i n rfl).app ((U).obj K)
  let e := (I (point)).mapIso shift ≪≫ etaleModuleInverseImageHomologyIso Λ (point) ((U).obj K) n ≪≫
    (H n).mapIso (relativeFrequency_integral k Ω m Λ ψ B o j jc w K)
  exact Γ.mapIso e ≪≫ (etaleModuleDerivedGlobalSectionsHomologyIsoOfIsSepClosed Ω Λ _ n).symm

end DimensionGrowth.Fourier
