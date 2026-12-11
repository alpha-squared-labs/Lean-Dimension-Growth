/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalBoundarySmooth
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinaryKummerCoefficients
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSelectedCompactRows
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LevelChange

/-! The smooth-leading-form family with the original finite-ring phase.
The same resolved boundary works at each precision of the character order. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier
  Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.WeilDeformation
open DimensionGrowth.PhasePair DimensionGrowth.Fourier DimensionGrowth.ArtinSchreierTwist.SchemeMonodromy
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

section Cover
variable {S X Y : Scheme.{0}} [IsNoetherian S] (k : Type) [Field k] (s : S ⟶ Spec (.of k))
  (N : ℕ) [NeZero N] (invert : N.Coprime (ringChar k)) (Λ : Type) [CommRing Λ] [Finite Λ]
  (σ : ZMod N →+* Λ) (M : ModuleCat.{1} Λ) [Finite M]
  (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (j : CompactificationOf (Over.mk f))
  (e : Y ⟶ X) [IsFinite e] [Etale e] (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank e d]
  (cop : d.Coprime N) (G : EtaleModules.{0,0} Λ X)
local notation "res" W:arg => etaleModuleRestrictScalars σ W
local notation "C" W:arg A:arg => constantSheaf (Scheme.smallEtaleTopology W) (ModuleCat.{1} A)
local notation "R₀" => ZMod N

include s invert cop σ in
/-- A finite coefficient ring may carry a nontrivial character even when
its prime subring does not. Restricting the whole finite module along its
prime subring preserves the compact-image calculation. -/
theorem finiteRingCompactLisseOfTrivializingCover
    (triv : (etaleModuleInverseImage.{0,0} Λ e).obj G ≅ (C Y Λ).obj M)
    (strata : SmoothProperStrata S (e ≫ f)) (i : ℕ) :
    IsFiniteTypeLocallyConstant Λ S.smallEtaleTopology (relativeCompactCohomology Λ f j G i) := by
  let M₀ := (ModuleCat.restrictScalars.{1} σ).obj M
  have : Finite M₀ := inferInstanceAs (Finite M)
  let restricted := ((etaleModuleInverseImageRestrictScalars σ e).app G) ≪≫
    (res Y).mapIso triv ≪≫ (etaleModuleRestrictScalarsConstantIso σ Y).app M
  have loc := compactLisseOfTrivializingCover k s N invert M₀
    ((ModuleCat.isFG_iff _).mpr Module.Finite.of_finite) f j e d cop ((res X).obj G) restricted strata i
  let cmp := ((lowerShriekHomologyIsoSingle (R₀) f j i).app ((res X).obj G)).symm ≪≫
    (lowerShriekHomologyRestrictScalarsIso σ f j i).app G ≪≫
    (res S).mapIso ((lowerShriekHomologyIsoSingle Λ f j i).app G)
  exact finiteRestriction_reflectsLissity σ S _ (isFiniteTypeLocallyConstant_congr _ _ cmp loc)

end Cover

section ParameterOpen
variable (k : Type) [Field k] [Fintype k] (m d : ℕ)
local notation "S" => (parameterOpen k m d).toScheme
local notation "R" => CoeffRing k (m+1) (d+1)
local notation "T" => Poly (R) (m+1)
local notation "π" => Spec.algebraMap (R) (T)
local notation "u" => (parameterOpen k m d).ι
local notation "a" => pullback.fst (π) (u)
local notation "p" => pullback.snd (π) (u)
local notation "v" => coverHom k (T) (universalPhase k (m+1) (d+1))
local notation "b" => pullback.fst (v) (a)
local notation "c" => pullback.snd (v) (a)
local instance : LocallyOfFiniteType (π) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
local instance : ConnectedSpace (Spec (.of (T))) := inferInstanceAs (ConnectedSpace (PrimeSpectrum (T)))
variable (ι : EllipticArtinSchreier.Coeff →+* ℂ) (ψ : AddChar k ℂ) (n : ℕ)
  (B : BigEtaleSite.{0}) (x : GeometricPoint (Spec (.of (Poly (CoeffRing k (m+1) (d+1)) (m+1)))))
  (jc : CompactificationOf (Over.mk (Spec.algebraMap (CoeffRing k (m+1) (d+1)) (Poly (CoeffRing k (m+1) (d+1)) (m+1)))))
open BettiPhaseGraph EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
local notation "Aₙ" => characterOrderLevel ι ψ (n+1)
local notation "χ" => originalOrderCharacter ι ψ n
local notation "G₀" => phaseLevelSheaf (Aₙ) (χ) B (familyTotal_size k (m+1) (d+1) B) x (universalPhase k (m+1) (d+1))

/-- On the entire smooth-leading-form coefficient open the universal
compact row for the original character is lisse at each positive precision. -/
theorem smoothLeadingOrderRows (odd : ringChar k ≠ 2) (tame : (d+1).Coprime (ringChar k)) (i : ℕ) :
    IsFiniteTypeLocallyConstant (Aₙ) (S).smallEtaleTopology (openCompactImage k m d (Aₙ) (χ) B x jc i) := by
  let Λ₀ := Aₙ
  let exponent := 2^(n+1)
  let scalar : ZMod exponent →+* Λ₀ := (orderLevelMap ι ψ (n+1)).comp (algebraMap (ZMod exponent) (Level k (n+1)))
  have invert := ((Nat.coprime_primes Nat.prime_two (CharP.char_is_prime k (ringChar k))).mpr odd.symm).pow_left (n+1)
  have unit := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two odd))).pow_right (n+1)
  let strata := strataOfReducedBoundary (universalModifiedCompactification k m d) (universalBoundarySmooth_of_tame k m d tame)
  let M₀ := ModuleCat.of Λ₀ (ULift.{1} Λ₀)
  have : IsNoetherian (S) := { __ := LocallyOfFiniteType.isLocallyNoetherian (u) }
  have : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (v) (Fintype.card k) := artinSchreierCoverRank k _ _
  have : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (c) (Fintype.card k) :=
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback (IsPullback.of_hasPullback (v) (a))
  let sq := IsPullback.of_hasPullback (π) (u)
  let h := pullback.condition (f := (v)) (g := (a))
  let change := (etaleModuleInverseImageCompIso Λ₀ (c) (a)).app (G₀)
  let cover := (etaleModuleInverseImageCompIso Λ₀ (b) (v)).app (G₀)
  let loc := familyPhaseTrivialOnCover k (m+1) (d+1) Λ₀ (χ) B x
  let trivial := change.symm ≪≫ eqToIso (congrArg (fun w ↦ (etaleModuleInverseImage.{0,0} Λ₀ w).obj (G₀)) h.symm) ≪≫
    cover ≪≫ (etaleModuleInverseImage.{0,0} Λ₀ (b)).mapIso loc ≪≫ (etaleModuleInverseImageConstantIso.{0,0} Λ₀ (b)).app M₀
  let P : ObjectProperty (EtaleModules.{0,0} Λ₀ (S)) :=
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} (S).smallEtaleTopology Λ₀
  refine P.prop_of_iso (relativeCompactBaseChangeIso Λ₀ jc sq (G₀) i) ?_
  exact finiteRingCompactLisseOfTrivializingCover k ((u) ≫ Spec.algebraMap k (R)) exponent invert Λ₀ scalar M₀
    (p) (jc.baseChange sq) (c) (Fintype.card k) unit _ trivial strata i
end ParameterOpen

end DimensionGrowth.WeilDeformation

