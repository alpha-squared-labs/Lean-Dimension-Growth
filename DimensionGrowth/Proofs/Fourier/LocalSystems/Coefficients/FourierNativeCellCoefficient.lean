/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierKummerArbitraryReduction
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedAllPrecisionOpen
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerPullback

/-! On every affine cell the integral sign and additive phase specialize
to the native tensor product over any finite coefficient ring. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
  Stacks.ArtinSchreier Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier EtaleLinearHom EtaleCompactSections
  ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory Sheaf.braidedCategory
  isMonoidal_W_etaleModules
set_option maxHeartbeats 650000
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Signed
variable {k A U D Λ : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  [CommRing U] [CommRing D] [CommRing Λ] [Finite Λ] (q : D →+* Λ) (t : U →+* A) (u : U)
  (et : Algebra.Etale U (KummerSign.Cover u)) (et' : Algebra.Etale A (KummerSign.Cover (t u)))
  (r : A) (χ : AddChar k Λ) (B : BigEtaleSite.{0})
  (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "up" => sheafCompose (Spec (.of A)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} Λ)
local notation "N" => (extendCoeff (Spec (.of A)) q).obj (KummerSign.signSheaf (t u) et' D)

/-- Specialization of a quadratic cell and reduction of its coefficient
ring keep the sign and its tensor with the original additive phase. -/
def finiteSigned_cellCoefficientIso : finiteEtaleSignedCoefficient q (t u) et' r χ ≅
    (I (sp t)).obj (finiteKummerCoefficient u et Λ) ⊗ affineFourierPhase k Λ χ B o r := by
  letI := t.toAlgebra
  let G := ArtinSchreierTwist.characterSheaf r (ArtinSchreierTwist.finiteEtale_fibre k A r).1 χ
  let sh := presheafToSheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} Λ)
  let e₀ : G ⊗ (N) ≅ (tensorCoefficientRight (N)).obj G :=
    (sheafificationIso G ⊗ᵢ sheafificationIso (N)) ≪≫ Functor.Monoidal.μIso sh _ _
  let e := (up).mapIso e₀ ≪≫ (liftedTensorCoefficientRight Λ (N)).app G
  let add := (multiplierPhaseCharacterIso χ B o r (ArtinSchreierTwist.finiteEtale_fibre k A r).1).some
  let native := (liftedModuleInverseImage Λ (sp t)).app (KummerSign.signSheaf u et Λ) ≪≫
    (up).mapIso (KummerSign.signSheaf_baseChange u (t u) rfl et et' Λ)
  let sign := (up).mapIso (kummerSign_arbitraryCoefficients q (t u) et') ≪≫ native.symm
  exact e ≪≫ (add ⊗ᵢ sign) ≪≫ β_ _ _
end Signed

end DimensionGrowth.Fourier
