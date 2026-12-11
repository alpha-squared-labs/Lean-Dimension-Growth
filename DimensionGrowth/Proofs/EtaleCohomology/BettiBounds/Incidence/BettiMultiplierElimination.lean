/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiClosedMultiplierImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.FiniteComposition
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineTopDirectImageRankOne

/-! A relative elimination step for Katz, Lemma 13. The remaining parameter
space may itself be mapped to any quasi-compact quasi-separated base.
The input and output are actual compact direct images through arbitrary
compactifications, so the calculation can be applied successively. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Polynomial
open Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (n : ℕ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin L)).obj (cover L (Polynomial L) Polynomial.X))
    (j₀ : CompactificationOf (Over.mk (affineLineStructureMap L)))
    {S A : Type} [CommRing S] [Algebra L S] [CommRing A] [Algebra L A]
local notation "Rₙ" => characterOrderLevel ι ψ n
local notation "ASₙ" => affineLineArtinSchreierSheaf L (Rₙ) (orderTraceCharacterLevel ι ψ L n) B o
local notation "Mod" A:arg => EtaleModules.{0,0} (Rₙ) (Spec (.of A))
local notation "pb" f:arg => etaleModuleInverseImage.{0,0} (Rₙ) f
local notation "pr" => Spec.algebraMap S S[X]
local notation "base" f:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
local notation "single" d:arg => DerivedCategory.Plus.singleFunctor _ d

/-- The common coefficient contributed by a multiplier. -/
def multiplierTopFactor : Mod L :=
  (DerivedCategory.Plus.homologyFunctor _ 2).obj
    ((derivedLowerShriek.{0,0} (affineLineStructureMap L) j₀ (Rₙ)).obj
      ((single 0).obj (𝟙_ (Mod (Polynomial L)))))

/-- Eliminate a multiplier before applying any further compact direct
image. The quotient presentation can keep the remaining polynomial variables.
The cohomological degree of the input increases by exactly two. -/
theorem multiplierCompact_eliminate (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (a b : S) (f : S →ₐ[L] A) (surj : Function.Surjective f)
    (ker : RingHom.ker f.toRingHom = Ideal.span ({a} : Set S))
    (G : Mod S) (hG : IsLocallyFreeEtaleModule (Rₙ) G)
    {Y : Scheme.{0}} [CompactSpace Y] [QuasiSeparatedSpace Y] (g : Spec (.of S) ⟶ Y)
    [IsSeparated g] [LocallyOfFiniteType g] (jX : CompactificationOf (Over.mk ((pr) ≫ g)))
    (jZ : CompactificationOf (Over.mk ((base f) ≫ g))) (d : ℤ) :
    Nonempty ((derivedLowerShriek.{0,0} ((pr) ≫ g) jX (Rₙ)).obj
      ((single d).obj (multiplierIntegrand (F := L) (Rₙ) a b G (ASₙ))) ≅
      (derivedLowerShriek.{0,0} ((base f) ≫ g) jZ (Rₙ)).obj ((single (d + 2)).obj
        ((pb (Spec.algebraMap L A)).obj (multiplierTopFactor ι ψ L n j₀) ⊗
          ((pb (base f)).obj G ⊗ (pb (multiplierConstantMap (F := L) (f b))).obj (ASₙ))))) := by
  have : IsClosedImmersion (base f) := IsClosedImmersion.spec_of_surjective _ surj
  have : LocallyOfFiniteType (affineLineStructureMap L) := locallyOfFiniteType_specPolynomial L
  let sq := TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial L S
  have : LocallyOfFiniteType (pr) := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq this
  have : QuasiCompact g := quasiCompact_of_compactSpace _
  let jg : CompactificationOf (Over.mk g) := Nonempty.some IsCofiltered.nonempty
  let jp := j₀.baseChange sq
  let P := derivedLowerShriek.{0,0} (pr) jp (Rₙ)
  let D := derivedLowerShriek.{0,0} g jg (Rₙ)
  let I := etaleModuleDirectImage.{0,0} (Rₙ) (base f)
  let M := multiplierIntegrand (F := L) (Rₙ) a b G (ASₙ)
  let N := (pb (Spec.algebraMap L A)).obj (multiplierTopFactor ι ψ L n j₀) ⊗
    ((pb (base f)).obj G ⊗ (pb (multiplierConstantMap (F := L) (f b))).obj (ASₙ))
  let shift₁ := ((DerivedCategory.Plus.singleFunctors (Mod (Polynomial S))).shiftIso (-d) d 0 (by omega)).app M
  let shift₂ := ((DerivedCategory.Plus.singleFunctors (Mod S)).shiftIso (-d) (d+2) 2 (by omega)).app (I.obj N)
  let one := (multiplierCompact_presentation ι ψ L n B o j₀ jp a b f surj ker G hG odd nt).some
  let shifted := P.mapIso shift₁.symm ≪≫ (P.commShiftIso (-d)).app _ ≪≫
    (shiftFunctor _ (-d)).mapIso one ≪≫ shift₂
  let first := (derivedLowerShriekCompIso (Rₙ) (pr) g jp jg jX).app
    ⟨(single d).obj M, isTorsionPlus_of_finite (Rₙ) _ _⟩
  let last := (derivedLowerShriekCompDirectImageIsoOfIsFinite (Rₙ) (base f) g jg jZ).app
    ⟨(single (d+2)).obj N, isTorsionPlus_of_finite (Rₙ) _ _⟩
  exact ⟨first ≪≫ D.mapIso (shifted ≪≫
    (Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso I (d+2)).app N) ≪≫ last.symm⟩

end DimensionGrowth.BettiPhaseGraph
