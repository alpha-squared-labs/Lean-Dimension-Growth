/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishingAmbient
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedArithmeticFlag
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiSquareCoverSectionFlag
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAmbientRestrictionGeometry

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
variable (h : Poly (Alg k) m)
local notation "chart" => multiplierChartAlgebra (L:=L) h
local notation "Aₙ" => ↥(multiplierRing (chart) n)
local notation "l" => algebraMap (Poly Ω m) (Localization.Away h)
local notation "up" A:arg => sheafCompose (Spec (.of A)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "pr" => multiplierSpec (multiplierGround (chart) n)
local notation "g" => multiplierSpec (V:=CommAlgCat.of L Ω) (W:=chart) (multiplierChartGround (L:=L) h)
local notation "value" p:arg => multiplierAmbientEvaluation (chart) (l) (MvPolynomial.map (algebraMap L Ω) p)
local notation "phase" p:arg => orderTraceDiagram ι ψ L (value p) ⋙ up (Aₙ)

def SignedArithmeticSections (D : ℕ) : Prop :=
  ∀ [Nontrivial (chart)] (p : MvPolynomial (Fin n ⊕ Fin m) L),p.totalDegree≤D →
    ∃ j : CompactificationOf (Over.mk ((pr) ≫ (g))), ∀ et : Algebra.Etale (chart) (KummerSign.Cover ((l) h)),
      let N := (up (chart)).obj (KummerSign.signSheaf ((l) h) et (O))
      let T := ((phase p) ⋙ tensorRight ((etaleModuleInverseImage.{0,0} (O) (pr)).obj N))
      Nonempty (SignedArithmeticRestrictions ι ψ L (m+n) D
          (fun q ↦ multiplierCompactOrderRank ι ψ ((pr) ≫ (g)) j q T))

theorem signedChartBound_of_arithmeticSections {D : ℕ} (pos : 0 < m) (odd : ringChar k ≠ 2)
    (nt : ψ ≠ 1) (large : D*2 < ringChar k) (data : SignedArithmeticSections ι ψ L (n:=n) h D) :
    AmbientSignedChartBound ι ψ L (n:=n) h D (3*(2*(D*2+1))^(m+n)) := by
  intro _ p deg
  obtain ⟨j,all⟩ := data p deg
  have : LocallyOfFiniteType (pr) := multiplierGroundSpec_finiteType n (chart)
  have : LocallyOfFiniteType (g) := multiplierChartGround_finiteType (L:=L) h
  refine ⟨j,fun et ds ↦ ?_⟩
  obtain ⟨F⟩ := all et
  apply F.bound ι ψ L nt odd large (by omega) _ ds
  intro q hq
  by_cases out : q < 0 ∨ 2*((m+n:ℕ):ℤ) < q
  · exact (ambientSectionRank_outside ι ψ L h odd (value p) j q out).2 _
  rw [← show (q.toNat:ℤ)=q by omega]
  exact (ambientSectionRank_below ι ψ L h odd (value p) j q.toNat (by omega)).2 et

end DimensionGrowth.BettiPhaseGraph
