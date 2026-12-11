/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSmoothLeadingBaseChange
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCriticalOrderLissity
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerCoverTrivialization

/-! Lissity on the entire parameter torus for the original binary phase
with smooth cubic leading form and any geometric linear frequency. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
  Stacks.EtaleCohomology Stacks.ConstantSheaf Stacks.ArtinSchreier
namespace DimensionGrowth.RatioLeray
open DimensionGrowth.Fourier WeilDeformation PhasePair EndpointOrthogonality EtaleCompactSections EtaleLinearHom
  EllipticArtinSchreier BettiPhaseGraph KummerSign ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  moduleCat_hasLimitsOfSize Deligne.smallEtaleModuleLift_preservesSheafification
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

private def finiteTrivialKummer (K : Type) [Field K] [IsAlgClosed K] (two : IsUnit (2:K))
    {A : Type} [CommRing A] [Nontrivial A] [Algebra K A] (et : Algebra.Etale A (Cover (1:A)))
    (Λ : Type) [CommRing Λ] : finiteKummerCoefficient 1 et Λ ≅ 𝟙_ (EtaleModules.{0,0} Λ (Spec (.of A))) := by
  let Y := Spec (.of A)
  let J := Y.smallEtaleTopology
  let up := ModuleCat.uliftFunctor.{1,0} Λ
  let U := sheafCompose J up
  let e := signSheaf_squareUnit K two (1:A) et Λ 1 (by simp)
  exact U.mapIso (e ≪≫ Sheaf.tensorUnitIsoConstantSheaf J (ModuleCat.{0} Λ)) ≪≫
    (constantCommuteCompose J up).app _ ≪≫ (etaleModuleTensorUnitIso Λ Y).symm

section Affine
variable {k K A : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K] [CommRing A] [Nontrivial A]
  [Algebra k K] [Algebra k A] [Algebra K A]
  (P : Poly K 2) (hom : P.IsHomogeneous 3) (smooth : singularCone P ⊆ {0})
  (v : Aˣ) (a b : A) (odd : ringChar k ≠ 2) (tame : Nat.Coprime 3 (ringChar k))
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "lift" => MvPolynomial.map (algebraMap K A) P
local notation "linear" => (C a*X 0 + C b*X 1 : Poly A 2)
local notation "F" => C (v:A) * (lift) + (linear)

include odd tame hom smooth in
/-- The actual compact row stays lisse for arbitrary affine families
of unit scalars and both linear frequencies, with trivial quadratic unit. -/
theorem binarySmoothAffine_signedRows (J : TauCeti.Compactification (Spec.algebraMap A (Poly A 2)))
    (et : Algebra.Etale (Poly A 2) (Cover (1:Poly A 2))) (q : ℕ) :
    signedRowLisse J ι ψ (F) 1 et q := by
  let B := BigEtaleSite.ofSet (∅ : Set Scheme.{0})
  let o := (nonempty_finiteEtaleFiber_cover k (Polynomial.X : Polynomial k) (affineLineOrigin k)).some
  apply (signedRowLisse_iff_finitePhase J ι ψ (F) 1 et B o q).mpr
  intro n
  let Λ := characterOrderLevel ι ψ (n+1)
  let χ := originalOrderCharacter ι ψ n
  let L := affineFourierPhase k Λ χ B o (F)
  have two : IsUnit (2:K) := by
    simpa only [map_ofNat] using (Ring.two_ne_zero odd).isUnit.map (algebraMap k K)
  let change := (finiteTrivialKummer K two et Λ ⊗ᵢ Iso.refl L) ≪≫ (λ_ L)
  let f := Spec.algebraMap A (Poly A 2)
  let H := DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLowerShriek.{0,0} f (stacksCompactification J) Λ ⋙
    DerivedCategory.Plus.homologyFunctor _ (q:ℤ)
  have lin : (linear).IsHomogeneous 1 := (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)
  have cub : (lift).IsHomogeneous 3 := hom.map _
  have hc : (C (v:A) * (lift)).IsHomogeneous 3 := by
    rw [← MvPolynomial.smul_eq_C_mul]
    exact (homogeneousSubmodule (Fin 2) A 3).smul_mem (v:A) cub
  have degree : (F).totalDegree ≤ 3 :=
    (totalDegree_add _ _).trans (max_le hc.totalDegree_le (lin.totalDegree_le.trans (by decide)))
  have lead : homogeneousComponent 3 (F) = C (v:A) * MvPolynomial.map (algebraMap K A) P := by
    rw [map_add,homogeneousComponent_eq_self hc,homogeneousComponent_eq_zero _ _ (lin.totalDegree_le.trans_lt (by decide : 1 < 3)),add_zero]
  have good := familyCoefficients_mapsTo_smooth k (m:=1) (d:=2) (F) degree P hom smooth v lead
  exact isFiniteTypeLocallyConstant_congr _ _ (H.mapIso change).symm
    (affineSmoothLeadingOrderRows k 1 2 (F) degree ι ψ n B o (stacksCompactification J) odd tame good q)

end Affine

variable {k K : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K] [Algebra k K]
  [Algebra k (LaurentPolynomial K)]
  (P : Poly K 2) (hom : P.IsHomogeneous 3) (smooth : singularCone P ⊆ {0}) (w : Vec K 3)
  (odd : ringChar k ≠ 2) (tame : Nat.Coprime 3 (ringChar k))
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "R" => LaurentPolynomial K
local notation "t" => (LaurentPolynomial.T 1 : R)
local notation "lift" => MvPolynomial.map (LaurentPolynomial.C : K →+* (R)) P
local notation "linear" => (C (LaurentPolynomial.C (w 0))*X 0 + C (LaurentPolynomial.C (w 1))*X 1 : Poly (R) 2)
local notation "F" => C (t) * (lift) + (linear)

include odd tame hom smooth in
/-- In characteristic different from two and three, for every smooth
homogeneous binary cubic and all linear frequencies, the original signed
compact row is locally constant in every degree at every precision. -/
theorem binarySmoothTorus_signedRows (J : TauCeti.Compactification (Spec.algebraMap (R) (Poly (R) 2)))
    (et : Algebra.Etale (Poly (R) 2) (Cover (1:Poly (R) 2))) (q : ℕ) :
    signedRowLisse J ι ψ (F) 1 et q :=
  binarySmoothAffine_signedRows P hom smooth (unitOfInvertible (t)) (LaurentPolynomial.C (w 0))
    (LaurentPolynomial.C (w 1)) odd tame ι ψ J et q

end DimensionGrowth.RatioLeray
