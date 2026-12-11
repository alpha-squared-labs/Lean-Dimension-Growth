/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralPhaseProjection
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalWittKernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.RestrictionOfScalarsNoncomm

/-! Restricting the genuine first additive order sheaf to binary scalars
allows the phase-coordinate cut to be chosen before its coefficient ring. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory MvPolynomial Stacks.ArtinSchreier
open Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  SmallEtale.hasWeakSheafify_over_moduleCat_ring moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Over the binary prime field the restriction of a finite locally free
system over any finite characteristic-two ring is again finite locally free. -/
theorem binaryRestriction_locallyFree {Λ : Type} [CommRing Λ] [Finite Λ] (ρ : ZMod 2 →+* Λ)
    (V : Scheme.{0}) (F : EtaleModules.{0,0} Λ V) (free : IsLocallyFreeEtaleModule Λ F) :
    IsLocallyFreeEtaleModule (ZMod 2) ((etaleModuleRestrictScalars ρ V).obj F) := by
  let J := V.smallEtaleTopology
  have fg : IsFiniteTypeLocallyConstant Λ J F := by
    intro U
    obtain ⟨S,W,g,cov,triv⟩ := free U
    refine ⟨S,W,g,cov,fun i ↦ ?_⟩
    obtain ⟨M,good,e⟩ := triv i
    exact ⟨M,(ModuleCat.isFG_iff _).mpr good.2,e⟩
  have fgb (M : ModuleCat.{1} Λ) (fin : ModuleCat.isFG Λ M) :
      ModuleCat.isFG (ZMod 2) ((ModuleCat.restrictScalars ρ).obj M) := by
    have := (ModuleCat.isFG_iff _).mp fin
    let : Finite M := Module.finite_of_finite Λ
    have : Finite ((ModuleCat.restrictScalars ρ).obj M) := ‹Finite M›
    exact (ModuleCat.isFG_iff _).mpr Module.Finite.of_finite
  have loc := isFiniteTypeLocallyConstant_restrictScalarsSheafNoncomm ρ J fgb F fg
  intro U
  obtain ⟨S,W,g,cov,triv⟩ := loc U
  refine ⟨S,W,g,cov,fun i ↦ ?_⟩
  obtain ⟨M,small,e⟩ := triv i
  exact ⟨M,⟨inferInstance,(ModuleCat.isFG_iff _).mp small⟩,e⟩

def firstCharacterOrderBinaryMap {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    ZMod 2 →+* characterOrderLevel ι ψ 1 := by
  have zero : ((2 : ℕ) : characterOrderLevel ι ψ 1) = 0 := by
    change Ideal.Quotient.mk ((Ideal.span ({(2:↥(characterOrder ι ψ))} : Set _))^1) 2 = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,pow_one]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact ZMod.castHom (ringChar.dvd zero) _

section Cell
variable {k : Type} [Field k] [Fintype k] {b : ℕ} (p n : ℕ) (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val))
local notation "j" => integralSignedGraphWeightIndex p n
local notation "h" => integralSignedGraphPhaseIndices p n
local notation "T" => integralSignedCellRing s (p+n+2) a (j)
local notation "u" => integralSignedCellCoordinate s (p+n+2) a (j) (j)
local notation "et" => (integralSignedCell_quadraticCover s (p+n+2) a (j)).1
local notation "π" => integralSignedCellProjection s a (j) (h)
local notation "I₂" f:arg => etaleModuleInverseImage.{0,0} (ZMod 2) f
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "Ω" => Alg k

/-- Tensor the actual binary Kummer sheaf with the first Artin–Schreier
order sheaf along the phase coordinate, restricted to binary scalars. -/
def originalBinaryPhaseProjectionLisseOn (θ : IntegralPatternRing (p+n+2) b s →+* Ω)
    (P : PrimeSpectrum (Poly Ω (p+1))) (d : Poly Ω (p+1)) : Prop :=
  ∀ (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (V : Scheme.{0}) [IsReduced V] (c : V ⟶ Spec (.of (Poly Ω (p+1)))),
    (∀ z : V,P.asIdeal ≤ (c z).asIdeal ∧ d ∉ (c z).asIdeal) →
    ∀ (Z : Scheme.{0}) (t : Z ⟶ Spec (.of (T))) (f : Z ⟶ V)
      (sq : IsPullback t f (π) (c ≫ sp (MvPolynomial.map (σ:=Fin (p+1)) θ))) (i : ℤ),
      let L := affineFourierPhase k (characterOrderLevel ι ψ 1) (originalOrderCharacter ι ψ 0) B o (X (Fin.last p) : Poly Ω (p+1))
      let M := (etaleModuleRestrictScalars (firstCharacterOrderBinaryMap ι ψ) _).obj L
      IsFiniteTypeLocallyConstant (ZMod 2) V.smallEtaleTopology
        (PhasePair.relativeCompactCohomology (ZMod 2) f ((integralProjectedCellCompactification p n s a (h)).baseChange sq)
          (((I₂ t).obj (finiteKummerCoefficient (u) (et) (ZMod 2))) ⊗ (I₂ f).obj ((I₂ c).obj M)) i)

theorem originalBinaryPhaseProjectionLisseOn_ofKummer (θ : IntegralPatternRing (p+n+2) b s →+* Ω)
    (P : PrimeSpectrum (Poly Ω (p+1))) (d : Poly Ω (p+1))
    (loc : integralProjectedCellKummerLisseOn p n s a (h) (ZMod 2) θ P d) :
    originalBinaryPhaseProjectionLisseOn p n s a θ P d := by
  intro ι ψ B o V _ c on Z t f sq i
  let Λ := characterOrderLevel ι ψ 1
  let χ := originalOrderCharacter ι ψ 0
  let L := affineFourierPhase k Λ χ B o (X (Fin.last p) : Poly Ω (p+1))
  have free : IsLocallyFreeEtaleModule Λ L := isLocallyFreeEtaleModule_inverseImage Λ _
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ χ B o)
  exact relativeCompactLisse_tensorOfBase _ f _ _ _ (isLocallyFreeEtaleModule_inverseImage _ c
    (binaryRestriction_locallyFree (firstCharacterOrderBinaryMap ι ψ) _ L free)) i (loc V c on Z t f sq i)
end Cell

/-- The bound precedes all the original character orders, including those
whose first precision has unbounded size as the field characteristic varies.
The cut is on the space of parameters and one phase coordinate. -/
theorem boundedPhase_uniformOriginalBinaryProjectionCut (b : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n), A.bounded b → ringChar k ≠ 2 →
      ∃ (s : IntegralPatternFormat (signedGraphFormatBudget b)) (θ : IntegralPatternRing (p+n+2) _ s →+* Alg k),
        (∀ y : Vec (Alg k) (p+n+2), y ∈ jointSignedGraph A ↔
          ∃! a : {a // a ∈ s.2}, y ∈ principalEquationPoints (integralSignedCellIdeal s (p+n+2) a.val)
            (integralSignedCellDenominator s (p+n+2) a.val (integralSignedGraphWeightIndex p n)) θ) ∧
        ∀ P : PrimeSpectrum (Poly (Alg k) (p+1)), ∃ d : Poly (Alg k) (p+1),d ∉ P.asIdeal ∧ d.totalDegree ≤ N ∧
          complexity {z | eval z d ≠ 0} (p+1+(N+1)+1) ∧ ∀ a ∈ s.2,originalBinaryPhaseProjectionLisseOn p n s a θ P d := by
  obtain ⟨N,cuts⟩ := boundedPhase_uniformKummerProjectionCut b 1 integralSignedGraphPhaseIndices (ZMod 2)
  refine ⟨N,fun k _ _ p n A size odd ↦ ?_⟩
  obtain ⟨s,θ,parts,all⟩ := cuts k p n A size odd
  refine ⟨s,θ,parts,fun P ↦ ?_⟩
  obtain ⟨d,nd,degree,cx,loc⟩ := all P
  exact ⟨d,nd,degree,cx,fun a ha ↦ originalBinaryPhaseProjectionLisseOn_ofKummer p n s a θ P d (loc a ha)⟩

end DimensionGrowth.Fourier
