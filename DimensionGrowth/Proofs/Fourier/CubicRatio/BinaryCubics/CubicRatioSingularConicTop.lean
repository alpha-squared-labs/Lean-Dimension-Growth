/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusLisseTwistedRow
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierFreePhaseEtaleSupport

/-! The actual conic over the fixed singular quadratic level in `Claim.cubicRatio`.
The rank-one phase of any Laurent polynomial in λ descends to the torus.
Adding the term −κρ therefore kills compact H² at every positive precision. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Polynomial
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.CubicRatio
open RatioLeray DimensionGrowth.Fourier BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  moduleCat_hasLimitsOfSize

variable {k K : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] [Algebra k (LaurentPolynomial K)]
    (U κ : K) [IsDomain (ratioTorusSource U true)] (u : U ≠ 0) (odd : (2:K) ≠ 0) (nz : κ ≠ 0)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "R" => LaurentPolynomial K
local notation "S" => ratioTorusSource U true
local notation "T" => Spec (.of (R))
local notation "Y" => Spec (.of (S))
local notation "D" => RatioChart.compactification U u true
local notation "ρ" => RatioChart.rho U true
local notation "w" => algebraMap (R) (S) (LaurentPolynomial.C (-κ)) * (ρ)
variable (B : BigEtaleSite.{0}) (hy : B.Contains (Spec (.of (ratioTorusSource U true))))
    (hr : B.Contains (Spec (.of (LaurentPolynomial K))))
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "A" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "θ" n:arg => originalOrderCharacter ι ψ n
local notation "phase" n:arg v:arg => affineFourierPhase k (A n) (θ n) B o (v)

include p odd nz hr hy in
/-- In particular h=bλ for the value b of the residual cubic plus
linear form at any geometric point of the fixed binary quadratic level.
The vanishing also holds for every Laurent polynomial h on the torus. -/
theorem singularConic_laurentCompactTwo (hk : ringChar k ≠ 2) (nt : ψ ≠ 1) (n : ℕ) (h : R) :
    Subsingleton ((((etaleModuleGlobalSections.{0,0} (A n) (D).Xbar).rightDerivedPlus (2:ℤ)).obj
      ((etaleModuleExtensionByZero.{0,0} (A n) (D).j).obj
        (phase n (algebraMap (R) (S) h + (w)))))) := by
  let F := phase n h
  have loc := ClosedIncidence.free_to_lisse (M:=F) (isLocallyFreeEtaleModule_inverseImage (A n) _
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k (A n) (θ n) B o))
  have zero := ratioTorus_lisseTwistedRowCompactTwo (p:=p) U κ true B hy hr o u odd nz ι ψ hk nt n F loc
  let a := Algebra.algHom k (R) (S)
  let e := (affineFourierPhase_pullback k (A n) (θ n) B o a h ⊗ᵢ Iso.refl (phase n (w))) ≪≫
    (affineFourierPhase_add k (A n) (θ n) B o (algebraMap (R) (S) h) (w)).some
  let H := etaleModuleExtensionByZero.{0,0} (A n) (D).j ⋙
    (etaleModuleGlobalSections.{0,0} (A n) (D).Xbar).rightDerivedPlus (2:ℤ)
  exact @Function.Injective.subsingleton _ _ _ (H.mapIso e).symm.toLinearEquiv.injective zero

end DimensionGrowth.CubicRatio
