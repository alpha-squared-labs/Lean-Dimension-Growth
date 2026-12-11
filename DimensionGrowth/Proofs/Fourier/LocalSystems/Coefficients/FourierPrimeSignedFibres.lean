/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeParameterTower
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedParameterFibres

/-! The prime-field parameter works for the actual quadratic twist and
for every geometric fibre of a fixed affine family. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
open EtaleCompactSections EtaleLinearHom MonoidalCategory
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory
  sliceDense sliceSheafify sliceLocallyBijective
  etaleModuleInverseImage_preservesFiniteColimits hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [Algebra (ZMod p) k]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
local notation "θₚ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
local notation "Λ" n:arg => characterOrderLevel ι (θₚ) ((n:ℕ)+1)
local notation "θ" n:arg => originalOrderCharacter ι (θₚ) n
local notation "q" n:arg => binaryOrderLevelCongr (characterOrder_eq_primeOrder (p:=p) ι ψ nt) n
local notation "χ" n:arg => ((q n).toMonoidHom.compAddChar (originalOrderCharacter ι ψ n))

/-- The scalar is chosen before the entire signed family, including its
unit and its precision. Both sides use the same quadratic cover. -/
theorem signedSheaf_primeFieldParameter (odd : p ≠ 2) :
    ∃ a : kˣ, ∀ (A : Type) [CommRing A] [Nontrivial A] [Algebra k A] [Algebra (ZMod p) A]
      [IsScalarTower (ZMod p) k A] (u : A) (et : Algebra.Etale A (KummerSign.Cover u)) (r : A)
      (n : ℕ) (R : Type) [CommRing R] (f : R →+* Λ n),
      Nonempty (finiteEtaleSignedCoefficient f u et r (χ n) ≅
        finiteEtaleSignedCoefficient f u et (algebraMap k A (a:k)*r) (θ n)) := by
  obtain ⟨a,cmp⟩ := originalSheaf_primeFieldParameterTower (p:=p) ι ψ nt odd
  refine ⟨a,fun A _ _ _ _ _ u et r n R _ f ↦ ?_⟩
  obtain ⟨iso,_⟩ := cmp A r
  let X := Spec (.of A)
  let Q := (extendCoeff X f).obj (KummerSign.signSheaf u et R)
  let up := sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ n))
  exact ⟨up.mapIso ((tensorRight Q).mapIso (iso n))⟩

/-- Every signed compact cohomology module of every geometric fibre is
carried by the same multiplier to the scaled prime-field coefficient. -/
theorem signedCompactFibre_primeFieldParameter (odd : p ≠ 2) :
    ∃ a : kˣ, ∀ (A : Type) [CommRing A] [Nontrivial A] [Algebra k A] [Algebra (ZMod p) A]
      [IsScalarTower (ZMod p) k A] (u : A) (et : Algebra.Etale A (KummerSign.Cover u)) (r : A)
      (n : ℕ) (R : Type) [CommRing R] (f : R →+* Λ n)
      (Y : Scheme.{0}) (π : Spec (.of A) ⟶ Y) [LocallyOfFiniteType π] [QuasiCompact π] [IsSeparated π]
      (j : CompactificationOf (Over.mk π)) (z : GeometricPoint Y) (i : ℤ),
      Nonempty (geometricCompactFibre π j (finiteEtaleSignedCoefficient f u et r (χ n)) z i ≅
        geometricCompactFibre π j (finiteEtaleSignedCoefficient f u et (algebraMap k A (a:k)*r) (θ n)) z i) := by
  obtain ⟨a,cmp⟩ := signedSheaf_primeFieldParameter (p:=p) ι ψ nt odd
  refine ⟨a,fun A _ _ _ _ _ u et r n R _ f Y π _ _ _ j z i ↦ ?_⟩
  obtain ⟨iso⟩ := cmp A u et r n R f
  let fiber := etaleModuleInverseImage.{0,0} (Λ n) (pullback.fst π z.hom)
  let H := compactlySupportedCohomologyGroup.{0,0} z.residueField (pullback.snd π z.hom)
    (j.baseChange (IsPullback.of_hasPullback π z.hom)) (Λ n) i
  exact ⟨H.mapIso ((DerivedCategory.Plus.singleFunctor _ 0).mapIso (fiber.mapIso iso))⟩

end DimensionGrowth.Fourier
