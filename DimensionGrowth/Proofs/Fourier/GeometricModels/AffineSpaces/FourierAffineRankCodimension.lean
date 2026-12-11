/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierRelativeSupportCoordinates
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierOrderPhaseStalk
import Mathlib.Algebra.AlgebraicCard

/-! The affine pure-phase reduction of the ordinary frequency codimension
estimate to upper support on the single shifted compact input at precision one. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Twists
open DimensionGrowth.Fourier BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {p n m : ℕ} (T : Twists k p n m)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {S : Type} [CommRing S] [Nontrivial S] [Algebra (Alg k) S] [Algebra k S]
    [IsScalarTower k (Alg k) S] [Algebra.FiniteType (Alg k) S] (z : Vec (Alg k) p) (x : Fin n → S)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "Ω" => Alg k
local notation "Λ" => characterOrderLevel ι ψ 1
local notation "χ" => originalOrderCharacter ι ψ 0
local notation "V" => MvPolynomial (Fin m) (Alg k)
local notation "ev" => (MvPolynomial.aeval x : Poly (Alg k) n →ₐ[Alg k] S)
local notation "out" => Spec.map (CommRingCat.ofHom ((MvPolynomial.aeval (T.chartOutput z x) :
  (V) →ₐ[Ω] S).restrictScalars k).toRingHom)
local notation "U" => (DerivedCategory.Plus.singleFunctor _ (0:ℤ)).obj (𝟙_ (EtaleModules.{0,0} (Λ) (Spec (.of S))))
local notation "H" q:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (Λ) (Spec (.of (V)))) q

/-- The shifted compact output whose first-precision Fourier stalk
detects the original chart rank. The input is independent of frequency. -/
@[expose] def chartOutput_firstInput (jh : CompactificationOf (Over.mk (out))) (e : ℤ) :=
  ((derivedLowerShriek.{0,0} (out) jh (Λ)).obj
    ((affineFourierTwist k (Λ) (χ) B o ((ev) (T.phasePolynomial z 0))).obj (U)))⟦e⟧

/-- Each frequency may use its own compactification of the affine source. A bounded constructible
shifted compact input satisfying the residual upper support bound gives the
original characteristic-zero rank locus codimension at least d-e. -/
theorem chartOutput_rankCodimension_models (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (jh : CompactificationOf (Over.mk (out))) (j : CompactificationOf (Over.mk (blockProjection (Ω) m)))
    (C : Vec (Alg k) m → TauCeti.Compactification (Spec.algebraMap (Ω) S)) (e d : ℕ) (high : e ≤ d) :
    let M := T.chartOutput_firstInput ι ψ z x B o jh e
    ∀ (l : ℤ) (h : ℕ), M.IsGE l → M.IsLE (l+h) →
      (∀ q, IsConstructibleEtaleModule (Λ) ((H q).obj M)) →
      etaleUpperSupport (Ω) (Λ) (fourierVectorBase (Ω) m) M 0 →
      codimAtLeast {w | compactTowerRank (C w).j (fourierIntegralLevelDiagram (k := k) ((ev) (T.phasePolynomial z w))) ι ψ d ≠ 0}
        (d-e) := by
  intro M l h lo hi co upper
  let W := {w | compactTowerRank (C w).j (fourierIntegralLevelDiagram (k := k) ((ev) (T.phasePolynomial z w))) ι ψ d ≠ 0}
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  have : Countable (Alg k) := Set.countable_univ_iff.mp
    ((Algebraic.countable k (Alg k)).mono (fun u _ ↦ Algebra.IsAlgebraic.isAlgebraic u))
  let c := Katz.finiteCharacterResidue ι ψ
  have bound := relativeVector_frequencyDimension k (Ω) m (Λ) (χ) B o j M (originalOrder_cardUnit c odd 0)
    (originalOrderCharacter_sum c odd nt 0) l 0 h lo hi upper co ((d:ℤ)-m-e) W
    (fun w hw ↦ T.chartOutput_rank_firstStalk ι ψ z x B o odd jh j (C w) w d e hw)
  rcases bound with empty | ⟨a,dim,cap⟩
  · exact Or.inl empty
  · refine Or.inr ⟨by omega,dim.le.trans ?_⟩
    exact_mod_cast (show a ≤ m-(d-e) by omega)

/-- For an affine source and pure additive phase, a bounded constructible
shifted compact input satisfying the residual upper support bound gives the
original characteristic-zero rank locus codimension at least d-e. -/
theorem chartOutput_rankCodimension (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (jh : CompactificationOf (Over.mk (out))) (j : CompactificationOf (Over.mk (blockProjection (Ω) m)))
    (C : TauCeti.Compactification (Spec.algebraMap (Ω) S)) (e d : ℕ) (high : e ≤ d) :
    let M := T.chartOutput_firstInput ι ψ z x B o jh e
    ∀ (l : ℤ) (h : ℕ), M.IsGE l → M.IsLE (l+h) →
      (∀ q, IsConstructibleEtaleModule (Λ) ((H q).obj M)) →
      etaleUpperSupport (Ω) (Λ) (fourierVectorBase (Ω) m) M 0 →
      codimAtLeast {w | compactTowerRank C.j (fourierIntegralLevelDiagram (k := k) ((ev) (T.phasePolynomial z w))) ι ψ d ≠ 0}
        (d-e) :=
  T.chartOutput_rankCodimension_models ι ψ z x B o odd nt jh j (fun _ ↦ C) e d high

end DimensionGrowth.Twists
