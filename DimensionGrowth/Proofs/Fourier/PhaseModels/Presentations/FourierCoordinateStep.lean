/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateBaseChange

/-! Extracting one coordinate of the sum phase. The other phase is pulled
through its integral and remains on the parameter-extended output. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {D E : Type} [CommRing D] [CommRing E]
    [Algebra k D] [Algebra k E] (φ : D →ₐ[k] E) (Λ : Type) [CommRing Λ] [Finite Λ]
    (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
local notation "pr" R:arg => Spec.map (CommRingCat.ofHom (Polynomial.C : Polynomial R →+* Polynomial (Polynomial R)))
local notation "m₁" => Polynomial.mapAlgHom φ
local notation "m₂" => Polynomial.mapAlgHom (m₁)
local notation "input" => coordinateInputAlg k E
local notation "coeff" => (Polynomial.CAlgHom : Polynomial E →ₐ[k] Polynomial (Polynomial E))
local notation "P" f:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "Cpt" f:arg j:arg => derivedLowerShriek.{0,0} f j Λ
local notation "cmp" f:arg j:arg => derivedLowerShriekToDirectImage.{0,0} Λ f j
local notation "T" s:arg => affineFourierTwist k Λ ψ B o s
local notation "phase" s:arg => affineFourierPhase k Λ ψ B o s
local notation "ex" s:arg => affineFourierPhase_exact k Λ ψ B o s
local notation "G" R:arg => coordinateIntegrand k Λ ψ B o R
variable (jc : CompactificationOf (Over.mk (Spec.map (CommRingCat.ofHom
  (Polynomial.C : Polynomial D →+* Polynomial (Polynomial D))))))
    (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (Polynomial D)))))
local notation "sq" => coordinateProjection_baseChange φ
local notation "je" => jc.baseChange (sq)
local notation "xK" => (P (sp (input))).obj ((P (sp (m₁))).obj K)
local notation "total" s:arg => (T (coordinatePair E + (coeff) s)).obj (xK)
local notation "res" s:arg => (T s).obj ((P (sp (m₁))).obj ((Cpt (pr D) jc).obj ((G D).obj K)))

/-- After adjoining arbitrary parameters and integrating xy+s(y), the
remaining phase s(y) twists the base change of the original integral. -/
def coordinateIntegral_extractPhase (s : Polynomial E) :
    (Cpt (pr E) (je)).obj (total s) ≅ res s := by
  have free : IsLocallyFreeEtaleModule Λ (phase s) :=
    isLocallyFreeEtaleModule_inverseImage Λ _ (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o)
  let hp := isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ (pr E) free)
  let twist := etaleModuleDerivedTensorRightIsoOfIso Λ (affineFourierPhase_pullback k Λ ψ B o (coeff) s).symm
    (ex ((coeff) s)) hp
  let source := ((affineFourierTwist_add k Λ ψ B o (coordinatePair E) ((coeff) s)).app (xK)).symm ≪≫
    (T ((coeff) s)).mapIso (coordinateIntegrand_baseChange φ Λ ψ B o K).symm ≪≫ twist.app _
  exact (Cpt (pr E) (je)).mapIso source ≪≫ coordinateIntegral_pullbackTwistIso Λ (sq) jc (phase s) free ((G D).obj K)

variable [IsDomain E] [IsIntegrallyClosed E] [Countable E] (unit : IsUnit (Fintype.card k : Λ))
    (sum : ∑ a : k, ψ a = 0)
include unit sum in
/-- If the other summand of the phase is independent of the eliminated
coordinate and its frequency, the first comparison is clean and the second
comparison on the remaining twisted input suffices for the full composite. -/
theorem coordinateIntegral_composite_of_remaining (r : E) {Z : Scheme.{0}} [CompactSpace Z] [QuasiSeparatedSpace Z]
    (g : Spec (.of (Polynomial E)) ⟶ Z) [IsSeparated g] [LocallyOfFiniteType g]
    (jg : CompactificationOf (Over.mk g)) (j : CompactificationOf (Over.mk ((pr E) ≫ g)))
    (remaining : IsIso ((cmp g jg).app (res (Polynomial.C r)))) :
    IsIso ((cmp ((pr E) ≫ g) j).app (total (Polynomial.C r))) := by
  have : LocallyOfFiniteType (pr E) := inferInstanceAs (LocallyOfFiniteType (Spec.algebraMap (Polynomial E) (Polynomial (Polynomial E))))
  apply coordinateComparison_comp Λ (pr E) g (je) jg j
  · have h := coordinateIntegral_compactToStar k Λ ψ B o E unit sum (je) ((P (sp (m₁))).obj K) (Polynomial.C r)
    have eq : (input) (Polynomial.C r) + coordinatePair E = coordinatePair E + (coeff) (Polynomial.C r) := by
      change (Polynomial.C r).map Polynomial.C + _ = _ + Polynomial.C (Polynomial.C r)
      rw [Polynomial.map_C,add_comm]
    rwa [eq] at h
  · exact (NatTrans.isIso_app_iff_of_iso _ (coordinateIntegral_extractPhase φ Λ ψ B o jc K (Polynomial.C r))).2 remaining

end DimensionGrowth.Fourier
