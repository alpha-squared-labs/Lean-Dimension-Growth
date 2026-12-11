/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeSignedFibres
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierKummerArbitraryReduction
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseRelativeKunneth
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierSharedCharacterOrder

/-! Change from the original character order to the order of the standard
prime-field character in the signed sheaf and its relative compact image. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.EtaleCohomology
  Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def restrictIdentityIso {R : Type} [CommRing R] {X : Scheme.{0}} (F : EtaleModules.{0,0} R X) :
    (etaleModuleRestrictScalars (RingHom.id R) X).obj F ≅ F :=
  ObjectProperty.isoMk _ (Functor.isoWhiskerLeft F.obj (ModuleCat.restrictScalarsId.{1} R))

/-- Equality of the integral orders identifies the signed coefficient as
a sheaf, including when the two presentations of the quadratic sign use
different coefficient rings and reduction maps. -/
def binaryOrderSignedCoefficientIso {k A D B : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A]
    [Algebra k A] [CommRing D] [CommRing B] {S T : Subalgebra ℤ_[2] Coeff} (eq : S=T) (n : ℕ)
    (q : D →+* binaryOrderLevel S n) (f : B →+* binaryOrderLevel T n)
    (u : A) (et : Algebra.Etale A (KummerSign.Cover u)) (r : A) (χ : AddChar k (binaryOrderLevel S n)) :
    finiteEtaleSignedCoefficient q u et r χ ≅
      (etaleModuleRestrictScalars (binaryOrderLevelCongr eq n).toRingHom (Spec (.of A))).obj
        (finiteEtaleSignedCoefficient f u et r ((binaryOrderLevelCongr eq n).toMonoidHom.compAddChar χ)) := by
  subst T
  let Λ := binaryOrderLevel S n
  let X := Spec (.of A)
  let up := sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} Λ)
  let sign := kummerSign_arbitraryCoefficients q u et ≪≫ (kummerSign_arbitraryCoefficients f u et).symm
  let add := characterSheaf r (finiteEtale_fibre k A r).1 χ
  let G := finiteEtaleSignedCoefficient f u et r χ
  exact up.mapIso ((tensorLeft add).mapIso sign) ≪≫ (restrictIdentityIso G).symm

/-- The same multiplier works on every affine algebra and for every
positive dyadic precision. Both reduction maps are the original maps
from the two distinct integral group rings. -/
theorem signedCoefficient_originalPrimeOrder {ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k] [Fintype k]
    [Algebra (ZMod ℓ) k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ℓ ≠ 2) :
    let θ := (ZMod.stdAddChar : AddChar (ZMod ℓ) ℂ)
    let eq := characterOrder_eq_primeOrder (p:=ℓ) ι ψ nt
    ∃ v : kˣ, ∀ (A : Type) [CommRing A] [Nontrivial A] [Algebra k A] [Algebra (ZMod ℓ) A]
      [IsScalarTower (ZMod ℓ) k A] (u : A) (et : Algebra.Etale A (KummerSign.Cover u)) (r : A) (n : ℕ),
      Nonempty (finiteEtaleSignedCoefficient ((orderLevelMap ι ψ (n+1)).comp (modPow k (n+1))) u et r
        (originalOrderCharacter ι ψ n) ≅
        (etaleModuleRestrictScalars (binaryOrderLevelCongr eq n).toRingHom (Spec (.of A))).obj
          (finiteEtaleSignedCoefficient ((orderLevelMap ι θ (n+1)).comp (modPow (ZMod ℓ) (n+1))) u et
            (algebraMap k A (v:k)*r) (originalOrderCharacter ι θ n))) := by
  intro θ eq
  obtain ⟨v,cmp⟩ := signedSheaf_primeFieldParameter (p:=ℓ) ι ψ nt odd
  refine ⟨v,fun A _ _ _ _ _ u et r n ↦ ?_⟩
  let q := (orderLevelMap ι ψ (n+1)).comp (modPow k (n+1))
  let f := (orderLevelMap ι θ (n+1)).comp (modPow (ZMod ℓ) (n+1))
  obtain ⟨e⟩ := cmp A u et r n _ f
  exact ⟨binaryOrderSignedCoefficientIso eq n q f u et r _ ≪≫
    (etaleModuleRestrictScalars (binaryOrderLevelCongr eq n).toRingHom (Spec (.of A))).mapIso e⟩

/-- Local constancy of the compact image over the identified order implies
local constancy over the original order after any geometric pullback,
using the supplied compactification in all integral degrees. -/
theorem binaryOrderCompact_lisse_of_iso {S T : Subalgebra ℤ_[2] Coeff} (eq : S=T) (n : ℕ)
    [Finite (binaryOrderLevel S n)] [Finite (binaryOrderLevel T n)] {X Z V : Scheme.{0}}
    (F : EtaleModules.{0,0} (binaryOrderLevel S n) X) (G : EtaleModules.{0,0} (binaryOrderLevel T n) X)
    (e : F ≅ (etaleModuleRestrictScalars (binaryOrderLevelCongr eq n).toRingHom X).obj G)
    (t : Z ⟶ X) (f : Z ⟶ V) (j : CompactificationOf (Over.mk f)) (i : ℤ)
    (loc : IsFiniteTypeLocallyConstant (binaryOrderLevel T n) V.smallEtaleTopology
      (PhasePair.relativeCompactCohomology _ f j ((etaleModuleInverseImage.{0,0} _ t).obj G) i)) :
    IsFiniteTypeLocallyConstant (binaryOrderLevel S n) V.smallEtaleTopology
      (PhasePair.relativeCompactCohomology _ f j ((etaleModuleInverseImage.{0,0} _ t).obj F) i) := by
  subst T
  let Λ := binaryOrderLevel S n
  let H := etaleModuleInverseImage.{0,0} Λ t ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙
    derivedLowerShriek.{0,0} f j Λ ⋙ DerivedCategory.Plus.homologyFunctor _ i
  exact isFiniteTypeLocallyConstant_congr _ _ (H.mapIso (e ≪≫ restrictIdentityIso G)).symm loc

end DimensionGrowth.Fourier
