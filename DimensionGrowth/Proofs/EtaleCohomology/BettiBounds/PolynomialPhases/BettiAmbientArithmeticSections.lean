/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedChartSections
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTowerArithmeticRank
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAmbientAffineRanks
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiArithmeticGeometricFiber
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionCoordinateRing
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionFlags
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionPrecision
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionSections

/-! The arithmetic Euler estimates for affine sections and their signed principal opens
control both branches once the geometric restrictions and the compact rank
comparisons on the integral towers are supplied. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite Stacks.EtaleCohomology MvPolynomial
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard multiplierRing_nontrivial Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)] {m n : ℕ}
local notation "O" => ↥(characterOrder ι ψ)
local notation "Ω" => Alg k
local notation "chart" => multiplierChartAlgebra (L:=L) (1 : Poly Ω m)
local notation "Aₙ" => ↥(multiplierRing (chart) n)
local notation "l" => algebraMap (Poly Ω m) (Localization.Away (1 : Poly Ω m))
local notation "up" => sheafCompose (Spec (.of (Aₙ))).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "pr" => multiplierSpec (multiplierGround (chart) n)
local notation "g" => multiplierSpec (V:=CommAlgCat.of L Ω) (W:=chart) (multiplierChartGround (L:=L) (1 : Poly Ω m))
local notation "v" p:arg => multiplierAmbientEvaluation (chart) (l) (MvPolynomial.map (algebraMap L Ω) p)
local notation "T" p:arg => orderTraceDiagram ι ψ L (v p) ⋙ up

def AdditiveArithmeticSections (D : ℕ) : Prop :=
  ∀ [Nontrivial (chart)] (p : MvPolynomial (Fin n ⊕ Fin m) L), p.totalDegree ≤ D →
    ∃ j : CompactificationOf (Over.mk ((pr) ≫ (g))),
      Nonempty (ArithmeticSectionRestrictions ι ψ L (m+n) D
        (fun q ↦ multiplierCompactOrderRank ι ψ ((pr) ≫ (g)) j q (T p)))

theorem additiveChartBound_of_arithmeticSections {D : ℕ} (pos : 0 < m) (odd : ringChar k ≠ 2)
    (nt : ψ ≠ 1) (large : D*2 < ringChar k) (data : AdditiveArithmeticSections ι ψ L (m:=m) (n:=n) D) :
    AmbientAdditiveChartBound ι ψ L (m:=m) (n:=n) 1 D (3*(2*(D*2+1))^(m+n)) := by
  intro _ p deg
  obtain ⟨j,⟨F⟩⟩ := data p deg
  have : LocallyOfFiniteType (pr) := multiplierGroundSpec_finiteType n (chart)
  have : LocallyOfFiniteType (g) := multiplierChartGround_finiteType (L:=L) (1 : Poly Ω m)
  refine ⟨j,fun ds ↦ F.bound ι ψ L nt odd large (by omega) ?_ ds⟩
  intro q hq
  by_cases out : q < 0 ∨ 2*((m+n:ℕ):ℤ) < q
  · exact (ambientSectionRank_outside ι ψ L 1 odd (v p) j q out).1
  rw [← show (q.toNat:ℤ)=q by omega]
  exact (ambientSectionRank_below ι ψ L 1 odd (v p) j q.toNat (by omega)).1

end DimensionGrowth.BettiPhaseGraph
namespace DimensionGrowth
open BettiPhaseGraph EllipticArtinSchreier

def AmbientArithmeticSectionInput (ι : Coeff →+* ℂ) : Prop :=
  ∀ m n e : ℕ, 0 < m → ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ),
    (e+1)*2 < ringChar k → ringChar k ≠ 2 → ψ ≠ 1 →
    ∀ (L : IntermediateField k (Alg k)) [FiniteDimensional k L] [Fintype L],
      AdditiveArithmeticSections ι ψ L (m:=m) (n:=n) (e+1) ∧
        ∀ j : Fin m, SignedArithmeticSections ι ψ L (n:=n) (X j) (e+1)

theorem uniformBetti_of_arithmeticSections (seed : EtaleData) (ι : Coeff →+* ℂ)
    (input : AmbientArithmeticSectionInput ι) :
    Claim.uniformBetti ((seed.withBettiGraphRanks ι).withGeometricRanks ι) := by
  apply uniformBetti_of_ambientCoordinateBounds
  intro m r e pos
  let b := 2*((e+1)*2+1)
  refine ⟨3*b^(m+r),(e+1)*2,?_⟩
  intro k _ _ ψ large odd nt L _ _ n hn
  have cap : 3*b^(m+n) ≤ 3*b^(m+r) := Nat.mul_le_mul_left 3
    (Nat.pow_le_pow_right (by dsimp [b]; omega) (Nat.add_le_add_left hn m))
  obtain ⟨add,sign⟩ := input m n e pos k ψ large odd nt L
  constructor
  · intro _ P deg
    obtain ⟨j,h⟩ := additiveChartBound_of_arithmeticSections ι ψ L pos odd nt large add P deg
    exact ⟨j,fun ds ↦ (h ds).trans cap⟩
  · intro u _ P deg
    obtain ⟨j,h⟩ := signedChartBound_of_arithmeticSections ι ψ L (X u) pos odd nt large (sign u) P deg
    exact ⟨j,fun et ds ↦ (h et ds).trans cap⟩

end DimensionGrowth
