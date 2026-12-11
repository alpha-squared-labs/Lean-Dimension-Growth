/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSelectedCriticalCompactTwo
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuotientScalarsLocallyConstant

/-! Whole-torus lissity of the actual signed row in the original order,
and its consequence on the compactified ratio curve. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ConstantSheaf Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.RatioLeray
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom BettiPhaseGraph DimensionGrowth.Fourier
  EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients PhasePair
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  {Y : Scheme.{0}} {f : Spec (.of A) ⟶ Y} (C : TauCeti.Compactification f)
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r v : A) (et : Algebra.Etale A (Cover v))
local notation "O" => ↥(characterOrder ι ψ)
local notation "sgn" => (extendCoeff (Spec (.of A)) (characterOrderMap ι ψ).toRingHom).obj (signSheaf v et (Integral k))
local notation "T" => orderTraceDiagram ι ψ k r ⋙ tensorCoefficientRight (sgn)
local notation "row" q:arg => (T) ⋙ chartCompactHigherImage C (O) q

/-- Lissity of every positive-precision member of the original signed
compact row, regarded as a sheaf over the character order. -/
def signedRowLisse (q : ℕ) : Prop :=
  ∀ n : ℕ, IsFiniteTypeLocallyConstant (O) Y.smallEtaleTopology
    ((sheafCompose Y.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))).obj
      ((row q).obj (Opposite.op (n+1))))

/-- The degree-two compact part of the signed relative row in the category
of towers with two inverted. -/
@[expose] def signedRowCompactTwoZero {P : Scheme.{0}} (j : Y ⟶ P) [IsOpenImmersion j] (q : ℕ) : Prop :=
  IsZero ((binaryDenominators _).Q.obj ((row q) ⋙ fourierCompactModuleFunctor j (O) 2))

/-- Passing between the original order and its finite quotient detects
finite-type lissity of the very same compact row, in both directions. -/
theorem signedRowLisse_iff_finitePhase (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X)) (q : ℕ) :
    signedRowLisse C ι ψ r v et q ↔ ∀ n : ℕ,
      let Aₙ := characterOrderLevel ι ψ (n+1)
      IsFiniteTypeLocallyConstant Aₙ Y.smallEtaleTopology
        (relativeCompactCohomology Aₙ f (stacksCompactification C)
          (finiteKummerCoefficient v et Aₙ ⊗ affineFourierPhase k Aₙ (originalOrderCharacter ι ψ n) B o r) q) := by
  apply forall_congr'
  intro n
  let I := (Ideal.span ({(2:O)} : Set (O)))^(n+1)
  let Aₙ := characterOrderLevel ι ψ (n+1)
  let F := relativeCompactCohomology Aₙ f (stacksCompactification C)
    (finiteKummerCoefficient v et Aₙ ⊗ affineFourierPhase k Aₙ (originalOrderCharacter ι ψ n) B o r) q
  let e := selectedCompactRow_finitePhaseIso ι ψ r v et f C B o n q
  let change := Stacks.ModuleSheaf.isFiniteTypeLocallyConstantModuleSheaf_restrictQuotientScalars_iff.{0,0,1,0}
    Y.smallEtaleTopology (O) I F
  exact ⟨fun h ↦ change.mp (isFiniteTypeLocallyConstant_congr _ _ e h),
    fun h ↦ isFiniteTypeLocallyConstant_congr _ _ e.symm (change.mpr h)⟩

variable {K D : Type} [Field K] [IsAlgClosed K] [Algebra k (LaurentPolynomial K)]
    [CommRing D] [Nontrivial D] [Algebra k D]
    (U κ : K) (c : Bool) [IsDomain (ratioTorusSource U c)]
    (α : A →ₐ[k] D) (β : ratioTorusSource U c →ₐ[k] D)
local notation "R" => LaurentPolynomial K
local notation "S" => ratioTorusSource U c
local notation "sp" g:arg => Spec.map (CommRingCat.ofHom g)
local notation "W" => algebraMap (R) (S) (LaurentPolynomial.C (-κ)) * RatioChart.rho U c
variable (g : Spec (.of A) ⟶ Spec (.of (LaurentPolynomial K))) [LocallyOfFiniteType g] [IsSeparated g] [QuasiCompact g]
  (J : TauCeti.Compactification g) (sq : IsPullback (sp α.toRingHom) (sp β.toRingHom) g (Spec.algebraMap (LaurentPolynomial K) (ratioTorusSource U c)))
  (N : TauCeti.Compactification (sp β.toRingHom)) (et' : Algebra.Etale D (Cover (α v)))
  (u : U ≠ 0) (nz : κ ≠ 0) (odd : (2:K) ≠ 0) (hk : ringChar k ≠ 2) (nt : ψ ≠ 1)

include sq nz odd hk nt in
/-- Only the unpulled torus row is required to be lisse. At each finite
precision the restriction-of-scalars comparison takes its original-order
lissity to that of the actual finite-ring compact image. -/
theorem selectedRatioCritical_of_signedRowLisse (q : ℕ) (loc : signedRowLisse J ι ψ r v et q) :
    signedRowCompactTwoZero N ι ψ (α r + β (W)) (α v) et' (RatioChart.compactification U u c).j q := by
  let Y := Spec (.of (S))
  let Z := Spec (.of (R))
  let B := BigEtaleSite.ofSet ({Y,Z} : Set Scheme.{0})
  have hy : B.Contains Y := BigEtaleSite.contains_ofSet _ (by simp)
  have hz : B.Contains Z := BigEtaleSite.contains_ofSet _ (by simp)
  let o := (nonempty_finiteEtaleFiber_cover k (Polynomial.X : Polynomial k) (affineLineOrigin k)).some
  apply (binaryDenominators _).Q.map_isZero
  apply selectedRatioCriticalRow_zero U κ c α β g J sq N ι ψ r v et et' u nz odd hk nt B hy hz o q
  exact (signedRowLisse_iff_finitePhase J ι ψ r v et B o q).mp loc

end DimensionGrowth.RatioLeray
