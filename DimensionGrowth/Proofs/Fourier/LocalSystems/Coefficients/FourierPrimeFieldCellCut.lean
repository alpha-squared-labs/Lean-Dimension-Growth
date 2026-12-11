/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeFieldSignedCell
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierFixedCharacterComponentCut
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeSignedFibres

/-! Uniform principal cuts in a fixed odd residue characteristic for the
universal signed cell, with the multiplier in the additive phase. -/
@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {b : ℕ} (p n : ℕ) (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val))
    (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ℓ ≠ 2)]
local notation "dim" => p+n+2
local notation "j" => integralSignedGraphWeightIndex p n
local notation "h" => integralSignedGraphParameterIndex p n
local notation "S" => Poly (primePhaseCoefficientRing (m := (dim)) s ℓ) p
local notation "A" => primeFieldSignedCellRing s a (j) (h) ℓ
local notation "β" => primeFieldSignedCellParameterMap s a (j) (h) ℓ
local notation "γ" => primeFieldSignedCellInclusion s a (j) (h) ℓ
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "π" => (sp (β) : Spec (A) ⟶ Spec (.of (S)))
local notation "coord" t:arg => (γ) (integralSignedCellCoordinate s (dim) a (j) t)
local notation "u" => coord (j)
local notation "r" => (β) (MvPolynomial.C Polynomial.X) * coord ((0 : Fin 2).natAdd (p+n))
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod ℓ) ℂ)
local notation "sq₀" => primeFieldSignedCell_square s a (j) (h) ℓ
local notation "J" => (integralProjectedCellCompactification p n s a (h)).baseChange (sq₀)

local instance primeCellNontrivial : Nontrivial (A) :=
  primeFieldSignedCell_nontrivial s a (j) (h) ℓ Fact.out

abbrev primeFieldCellScalarAlgebra : Algebra (ZMod ℓ) (A) :=
  ((β).comp (MvPolynomial.C.comp (Polynomial.C.comp MvPolynomial.C))).toAlgebra

attribute [local instance] primeFieldCellScalarAlgebra

omit [Fact ℓ.Prime] [Fact (ℓ ≠ 2)] in
private theorem weightUnit : IsUnit (u) := (integralSignedCell_units s (dim) a (j)).2.map (γ)
theorem primeFieldSignedCell_coverEtale : Algebra.Etale (A) (KummerSign.Cover (u)) :=
  (KummerSign.cover_finiteEtale _ (weightUnit p n s a ℓ)
    (by simpa only [map_ofNat] using (integralSignedCell_units s (dim) a (j)).1.map (γ))).1

variable (ι : Coeff →+* ℂ)
local notation "Λ" t:arg => characterOrderLevel ι (χ) ((t:ℕ)+1)
local notation "q" t:arg => (orderLevelMap ι (χ) ((t:ℕ)+1)).comp (modPow (ZMod ℓ) (t+1))
local notation "G" t:arg => finiteEtaleSignedCoefficient (k := ZMod ℓ) («A» := ↥(A)) (q t) (u) (primeFieldSignedCell_coverEtale p n s a ℓ) (r) (originalOrderCharacter ι (χ) t)

/-- The compact cohomology of the signed prime-field cell after a
specialization of its coefficients and trace multiplier. -/
def primeFieldSignedCell_lisseOn {K : Type} [Field K] [Algebra (ZMod ℓ) K]
    (θ : IntegralPatternRing (dim) b s →+* K) (v : K) (P : PrimeSpectrum (Poly K p)) (d : Poly K p) : Prop :=
  ∀ (V : Scheme.{0}) [IsReduced V] (c : V ⟶ Spec (.of (Poly K p))),
          (∀ z, P.asIdeal ≤ (c z).asIdeal ∧ d ∉ (c z).asIdeal) →
          ∀ (Z : Scheme.{0}) (t : Z ⟶ Spec (A)) (f : Z ⟶ V)
            (sq : IsPullback t f (π) (c ≫ sp (MvPolynomial.map (σ := Fin p) (primePhaseSpecialization s ℓ θ v))))
            (l : ℕ) (i : ℤ), IsFiniteTypeLocallyConstant (Λ l) V.smallEtaleTopology
              (PhasePair.relativeCompactCohomology (Λ l) f ((J).baseChange sq)
                ((etaleModuleInverseImage.{0,0} (Λ l) t).obj (G l)) i)

/-- The same cut controls the actual compact direct image of the scaled
prime-field coefficient at all positive dyadic precisions, for arbitrary
graph coefficients and multiplier over any extension of the prime field. -/
theorem primeFieldSignedCell_uniformCut :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [Algebra (ZMod ℓ) K]
      (θ : IntegralPatternRing (dim) b s →+* K) (v : K) (P : PrimeSpectrum (Poly K p)),
      ∃ d : Poly K p, d ∉ P.asIdeal ∧ d.totalDegree ≤ N ∧
        primeFieldSignedCell_lisseOn p n s a ℓ ι θ v P d := by
  have : LocallyOfFinitePresentation (π) := MorphismProperty.of_isPullback
    (P := @LocallyOfFinitePresentation) (sq₀) (integralSignedCellProjection_finitePresentation s a (j) (h))
  obtain ⟨N,cut⟩ := signedOrder_uniformComponentPullback ι (χ) (u) (primeFieldSignedCell_coverEtale p n s a ℓ) (r) (π) (J)
    (weightUnit p n s a ℓ) (by simpa only [ringChar.eq (ZMod ℓ) ℓ] using (Fact.out : ℓ ≠ 2))
    MvPolynomial.totalDegree
  exact ⟨N,fun K _ _ θ v P ↦ cut K p _ (primePhaseSpecialization_parameters s ℓ θ v p).2 P⟩

end DimensionGrowth.Fourier
