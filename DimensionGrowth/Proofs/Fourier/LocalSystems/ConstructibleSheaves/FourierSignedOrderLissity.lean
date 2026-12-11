/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedPrincipalModels
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedSeparatedFamily
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedCoverBoundary

/-! The remaining uniform lissity test after positive-dimensional signed
equation charts with locally constant first compact coefficient are removed.
The bounds are fixed before the field and additive character. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier FiniteParameterChart
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {p n : ℕ}
local notation "loc" I:arg D:arg => Localization.Away (Ideal.Quotient.mk I D)
local notation "π" n:arg R:arg J:arg => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ Spec.algebraMap R (Poly R n)
local notation "cl" J:arg F:arg => Ideal.Quotient.mk J F

/-- The input consists of actual equations and signed functions, their algebra
points over the labelled principal open, and the first compact coefficient. -/
inductive SignedOrderPhaseChart (A : Phase k p n) (I : Ideal (Poly (Alg k) p)) (D : Poly (Alg k) p)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : Prop where
  | ofEquations (R : Type) [CommRing R] [Algebra k R] (J : Ideal (Poly R n)) [Nontrivial (Poly R n ⧸ J)]
      (F H : Poly R n) (B : BigEtaleSite.{0}) (hR : B.Contains (Spec (.of R)))
      (hZ : B.Contains (Spec (.of (loc I D)))) [IsSeparated (π n R J)] [LocallyOfFinitePresentation (π n R J)] [QuasiCompact (π n R J)]
      (j : CompactificationOf (Over.mk (π n R J))) (t : R →+* loc I D) (unit : IsUnit (cl J H))
      (et : Algebra.Etale (Poly R n ⧸ J) (KummerSign.Cover (cl J H)))
      (labels : ∀ z : points I D, Nonempty (SignedOrderEquationLabel I D J F H t A z))
      (first : ∀ i : ℤ, IsFiniteTypeLocallyConstant (characterOrderLevel ι ψ 1)
        (Spec (.of (loc I D))).smallEtaleTopology
        ((etaleModuleInverseImage.{0,0} (characterOrderLevel ι ψ 1) (Spec.map (CommRingCat.ofHom t))).obj
          (signedOrderCompactCohomology (cl J H) et (cl J F) B (B.obj _ hR) (π n R J) j ι ψ 0 i))) :
      SignedOrderPhaseChart A I D ι ψ

section Geometry
variable {A : Phase k p n} {I : Ideal (Poly (Alg k) p)} {D : Poly (Alg k) p} {ι : Coeff →+* ℂ} {ψ : AddChar k ℂ}
  {R : Type} [CommRing R] [Algebra k R] (J : Ideal (Poly R n)) [Nontrivial (Poly R n ⧸ J)]
  (F H : Poly R n) (B : BigEtaleSite.{0}) (hR : B.Contains (Spec (.of R)))
  (hZ : B.Contains (Spec (.of (loc I D)))) [IsSeparated (π n R J)] [LocallyOfFinitePresentation (π n R J)] [QuasiCompact (π n R J)]
  (j : CompactificationOf (Over.mk (π n R J))) (t : R →+* loc I D) (unit : IsUnit (cl J H))
  (et : Algebra.Etale (Poly R n ⧸ J) (KummerSign.Cover (cl J H)))
  (labels : ∀ z : points I D, Nonempty (SignedOrderEquationLabel I D J F H t A z))
  (odd : ringChar k ≠ 2) [IsIntegral (Spec (.of (Poly R n ⧸ J)))] [IsNormal (Spec (.of (Poly R n ⧸ J)))]
local notation "V₀" => Poly R n ⧸ J
local notation "Y" => B.obj _ hR

include labels odd hZ hR j unit et in
/-- Smooth proper strata for the actual additive cover give the required
positive-dimensional chart, allowing a varying unit and wild ramification. -/
theorem SignedOrderPhaseChart.ofAdditiveCoverStrata [IsNoetherian (Y).obj]
    [ConnectedSpace (Spec (.of (Stacks.ArtinSchreier.Ring k (cl J F))))]
    (s : (Y).obj ⟶ Spec (.of k))
    (strata : WeilDeformation.SmoothProperStrata (Y).obj ((Stacks.ArtinSchreier.coverHom k (V₀) (cl J F)) ≫ (π n R J))) :
    SignedOrderPhaseChart A I D ι ψ := by
  apply SignedOrderPhaseChart.ofEquations R J F H B hR hZ j t unit et labels
  have : LocallyOfFiniteType (π n R J) := ⟨fun {_} hU {_} hV hVU ↦ RingHom.FiniteType.of_finitePresentation
    ((π n R J).finitePresentation_appLE hU hV hVU)⟩
  exact signedOrder_of_additiveCoverStrata (cl J F) (cl J H) unit et odd B (Y) s (π n R J) j ι ψ strata
    (Spec.map (CommRingCat.ofHom t)) 0

include labels odd hZ hR j unit et in
/-- A cartesian product with an arbitrary fixed affine fibre and a separated
additive phase supplies the chart using only its equations and functions. -/
theorem SignedOrderPhaseChart.ofSeparatedFamily [ConnectedSpace (Spec (.of R))]
    {K X : Type} [Field K] [CommRing X] [Algebra k X] [ConnectedSpace (Spec (.of X))]
    (f : Spec (.of X) ⟶ Spec (.of K)) [IsSeparated f] [LocallyOfFinitePresentation f] [QuasiCompact f]
    (s : Spec (.of R) ⟶ Spec (.of K)) (a : X →ₐ[k] V₀) (v : R →ₐ[k] V₀)
    (factor : PhasePair.coordinateSpec k v = (π n R J))
    (sq : IsPullback (PhasePair.coordinateSpec k a) (PhasePair.coordinateSpec k v) f s)
    (jX : CompactificationOf (Over.mk f)) (hX : B.Contains (Spec (.of X))) (hV : B.Contains (Spec (.of (V₀))))
    (P : X) (Q : R) (phase : cl J F = a P + v Q) : SignedOrderPhaseChart A I D ι ψ := by
  apply SignedOrderPhaseChart.ofEquations R J F H B hR hZ j t unit et labels
  rw [phase]
  revert j
  rw [← factor]
  intro j
  exact signedOrder_separatedFamily f s a v sq jX B hX hR hV P Q (cl J H) unit et odd ι ψ j
    (Spec.map (CommRingCat.ofHom t)) 0
end Geometry

variable (base : EtaleData) (ι : Coeff →+* ℂ)
local notation "E" => base.withGeometricRanks ι

theorem SignedOrderPhaseChart.stalkModel (A : Phase k p n) (I : Ideal (Poly (Alg k) p)) [I.IsPrime]
    (D : Poly (Alg k) p) (nz : D ∉ I) (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) (i : ℕ)
    (chart : SignedOrderPhaseChart A I D ι ψ) (seed : (E).lisse A ψ i (points I D)) :
    Nonempty (LisseStalkModel (E) A ψ i (points I D)) := by
  cases chart with
  | ofEquations R J F H B hR hZ j t unit et labels first =>
    exact closedSignedOrder_principalStalkModel I D J F H B hR hZ j t unit et odd base ι A ψ nz i labels first seed

/-- The budget bounds the component and its principal cut. The arithmetic
family giving the first-precision certificate may depend on the input. -/
def coveredSignedOrder (A : Phase k p n) (C : Set (Vec (Alg k) p)) (ψ : AddChar k ℂ) (i t : ℕ) : Prop :=
  let I := vanishingIdeal (Alg k) C
  complexity C t ∧ ∃ D : Poly (Alg k) p, D ∉ I ∧ D.totalDegree ≤ t ∧ SignedOrderPhaseChart A I D ι ψ ∧
    (E).lisse A ψ i (points I D)

/-- Generic lisse models for components outside the finite-positive, finite-table,
étale and signed-order cases, with uniform complexity and a lower-dimensional
complement. -/
def RemainingIntegralSignedOrderModels (budget : ℕ → ℕ → ℕ := fun b c ↦ b+c+1) : Prop :=
  ∀ b c (p n : Fin (b+1)) (s : IntegralPhaseFormats b),
    ∃ u, ∀ (k : Type) [Field k] [Fintype k]
      (θ : MvPolynomial (PhaseParameterVariables p.val n.val b s) ℤ →+* Alg k)
      (A : Phase k p.val n.val) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (size : A.bounded b),
      IntegralPatternPresentsPhase A s θ → ψ ≠ 1 → ∀ i e (S C : Set (Vec (Alg k) p.val)),
      complexity S c → affineDim S = ↑(e : ℕ) → ∀ top : topComponent S C e,
      ¬ coveredFinitePositive base ι A size odd top ψ i c →
      ¬ coveredFiniteTable base ι A C ψ i (budget b c) →
      ¬ coveredEtalePresentation base ι A C ψ i (budget b c) →
      ¬ coveredSignedOrder base ι A C ψ i (budget b c) →
      ∃ U, complexity U u ∧ Nonempty (LisseStalkModel (E) A ψ i U) ∧ dimAtMost (C \ U) ((e:ℤ)-1)

/-- A bounded signed equation chart with lisse first precision discharges a
whole branch of the original common generic-lissity condition. -/
theorem genericLisseModels_iff_remainingSignedOrders (budget : ℕ → ℕ → ℕ := fun b c ↦ b+c+1) :
    GenericLisseModels (E) ↔ RemainingIntegralSignedOrderModels base ι budget := by
  rw [genericLisseModels_iff_remainingEtalePresentations base ι budget]
  constructor
  · intro all b c p n s
    obtain ⟨u,on⟩ := all b c p n s
    exact ⟨u,fun k _ _ θ A ψ odd size pres non i e S C cx dim top nf nt ne _ ↦
      on k θ A ψ odd size pres non i e S C cx dim top nf nt ne⟩
  · intro rest b c p n s
    obtain ⟨u,on⟩ := rest b c p n s
    let t := budget b c
    let h := b+(t+1)+1
    refine ⟨max u (t+h+t*h),fun k _ _ θ A ψ odd size pres non i e S C cx dim top nf nt ne ↦ ?_⟩
    by_cases order : coveredSignedOrder base ι A C ψ i t
    · obtain ⟨bound,D,nz,deg,chart,seed⟩ := order
      let I := vanishingIdeal (Alg k) C
      have closed : zeroLocus (Alg k) I = C := top.1
      let : I.IsPrime := top.2.1
      have le : p.val+(t+1)+1 ≤ h := by dsimp [h]; have := p.isLt; omega
      have cx' := points_complexity I D (closed ▸ bound) deg
      have low := points_dimension I D (closed ▸ top.2.2.1) nz
      exact ⟨points I D,cx'.enlarge ((Nat.add_le_add (Nat.add_le_add_left le t)
        (Nat.mul_le_mul_left t le)).trans (le_max_right ..)),
        chart.stalkModel base ι A I D nz odd ψ i seed,by simpa only [closed] using low⟩
    · obtain ⟨U,cu,model,low⟩ := on k θ A ψ odd size pres non i e S C cx dim top nf nt ne order
      exact ⟨U,cu.enlarge (le_max_left ..),model,low⟩

end DimensionGrowth.Fourier
