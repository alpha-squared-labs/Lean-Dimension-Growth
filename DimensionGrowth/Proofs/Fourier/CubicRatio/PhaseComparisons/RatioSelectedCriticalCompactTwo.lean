/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusLisseTwistedRow
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSelectedRowPullback
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleCohomologyIntComparison

/-! Compact H² of the actual critical signed row on either ratio curve. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ConstantSheaf Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.RatioLeray
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom BettiPhaseGraph DimensionGrowth.Fourier
  EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients PhasePair
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  moduleCat_hasLimitsOfSize
local instance (A : Type) [Ring A] (Y : Scheme.{0}) :
    EnoughInjectives (EtaleModules.{0,0} A Y) := etaleModules_enoughInjectives.{0,0} A Y
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

private def compactTwoRestrictEquiv {R Λ : Type} [CommRing R] [CommRing Λ] (σ : R →+* Λ)
    {Y P : Scheme.{0}} (j : Y ⟶ P) [IsOpenImmersion j] (F : ModSheaf Y R) (G : EtaleModules.{0,0} Λ Y)
    (e : (sheafCompose Y.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R)).obj F ≅
      (etaleModuleRestrictScalars σ Y).obj G) :
    (fourierCompactModuleFunctor j R 2).obj F ≃+
      (((etaleModuleGlobalSections.{0,0} Λ P).rightDerivedPlus (2:ℤ)).obj ((etaleModuleExtensionByZero.{0,0} Λ j).obj G)) := by
  let J := etaleModuleExtensionByZero.{0,0} R j
  let H := etaleModuleGlobalSections.{0,0} R P
  let a := (Stacks.DerivedIndexing.rightDerivedIso H 2).app (J.obj _) ≪≫
    (H.rightDerivedPlus (2:ℤ)).mapIso (J.mapIso e ≪≫ (etaleModuleExtensionByZeroRestrictScalars σ j).app G)
  let M := (etaleModuleExtensionByZero.{0,0} Λ j).obj G
  exact (((compactCurveDirectImageEquiv j R F 2).trans a.toLinearEquiv.toAddEquiv).trans
    (etaleModuleCohomologyAddEquivSheafH P ((etaleModuleRestrictScalars σ P).obj M) 2)).trans
    (etaleModuleCohomologyAddEquivSheafH P M 2).symm

variable {k K A D : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K] [Algebra k (LaurentPolynomial K)]
    [CommRing A] [Nontrivial A] [Algebra k A] [CommRing D] [Nontrivial D] [Algebra k D]
    (U κ : K) (c : Bool) [IsDomain (ratioTorusSource U c)] (α : A →ₐ[k] D) (β : ratioTorusSource U c →ₐ[k] D)
    (f : Spec (.of A) ⟶ Spec (.of (LaurentPolynomial K)))
    [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f] (C : TauCeti.Compactification f)
local notation "R" => LaurentPolynomial K
local notation "S" => ratioTorusSource U c
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "W" => algebraMap (R) (S) (LaurentPolynomial.C (-κ)) * RatioChart.rho U c
variable (sq : IsPullback (sp α.toRingHom) (sp β.toRingHom) f (Spec.algebraMap (LaurentPolynomial K) (ratioTorusSource U c)))
    (N : TauCeti.Compactification (Spec.map (CommRingCat.ofHom β.toRingHom)))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r v : A) (et : Algebra.Etale A (Cover v)) (et' : Algebra.Etale D (Cover (α v)))
local notation "O" => ↥(characterOrder ι ψ)
local notation "Rₙ" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "χ" n:arg => originalOrderCharacter ι ψ n
local notation "sign" Rg:arg v₀:arg e₀:arg => (extendCoeff (Spec (.of Rg)) (characterOrderMap ι ψ).toRingHom).obj (signSheaf v₀ e₀ (Integral k))
local notation "r₁" => α r + β (W)
local notation "T₀" => orderTraceDiagram ι ψ k r ⋙ tensorCoefficientRight (sign A v et)
local notation "T₁" => orderTraceDiagram ι ψ k (r₁) ⋙ tensorCoefficientRight (sign D (α v) et')
local notation "Q" => (binaryDenominators _).Q

local notation "π" n:arg => Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^((n:ℕ)+1))
local notation "up" => sheafCompose (Spec (.of (S))).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))


local notation "torus" => Spec (.of (R))
local notation "Y" => Spec (.of (S))
variable (u : U ≠ 0) (nz : κ ≠ 0) (odd : (2:K) ≠ 0) (hk : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (B : BigEtaleSite.{0}) (hy : B.Contains (Spec (.of (ratioTorusSource U c))))
    (hr : B.Contains (Spec (.of (LaurentPolynomial K))))
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "row" n:arg q:arg => relativeCompactCohomology (Rₙ n) f (stacksCompactification C)
  (finiteKummerCoefficient v et (Rₙ n) ⊗ affineFourierPhase k (Rₙ n) (χ n) B o r) q
local notation "J" => RatioChart.compactification U u c
local notation "target" q:arg => ((T₁) ⋙ chartCompactHigherImage N (O) q) ⋙ fourierCompactModuleFunctor (J).j (O) 2

include sq nz odd hk nt hy hr in
/-- For the original Kummer sign and original character order, lissity of
the unpulled torus row at each positive precision kills the whole critical
H² diagram on the actual compactified ratio curve. -/
theorem selectedRatioCriticalRow_zero (q : ℕ)
    (loc : ∀ n : ℕ, IsFiniteTypeLocallyConstant (Rₙ n) (torus).smallEtaleTopology (row n q)) :
    IsZero (target q) := by
  apply (Functor.isZero_iff _).mpr
  intro i
  obtain ⟨n,rfl⟩ := Opposite.op_surjective i
  cases n with
  | zero =>
    apply (fourierCompactModuleFunctor (J).j (O) 2).map_isZero
    apply (chartCompactHigherImage N (O) q).map_isZero
    apply (tensorCoefficientRight (sign D (α v) et')).map_isZero
    apply (IsZero.iff_id_eq_zero _).mpr
    simpa only [pow_zero,one_nsmul] using orderTraceDiagram_exponent ι ψ k (r₁) 0
  | succ n =>
    let p := ringChar k
    let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
    let : Algebra (ZMod p) k := ZMod.algebra _ _
    let twisted := ((etaleModuleInverseImage.{0,0} (Rₙ n) (Spec.algebraMap (R) (S))).obj (row n q)) ⊗
      affineFourierPhase k (Rₙ n) (χ n) B o (W)
    have van : Subsingleton ((((etaleModuleGlobalSections.{0,0} (Rₙ n) (J).Xbar).rightDerivedPlus (2:ℤ)).obj
      ((etaleModuleExtensionByZero.{0,0} (Rₙ n) (J).j).obj twisted))) :=
      ratioTorus_lisseTwistedRowCompactTwo (p:=p) U κ c B hy hr o u odd nz ι ψ hk nt n _ (loc n)
    let e := selectedCompactRow_ratioTwistIso U κ c α β f C sq N ι ψ r v et et' B o n q
    exact ModuleCat.isZero_iff_subsingleton.mpr (compactTwoRestrictEquiv (π n) (J).j _ twisted e).injective.subsingleton

end DimensionGrowth.RatioLeray
