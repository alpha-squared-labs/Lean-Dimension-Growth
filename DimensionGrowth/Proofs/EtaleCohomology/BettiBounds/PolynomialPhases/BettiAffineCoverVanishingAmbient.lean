/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishingChart
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishingLift

/-! The geometric order ranks on the original multiplier chart have their
full lower affine amplitude, including the pulled-back sign line. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier EtaleCompactSections EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel multiplierRing_nontrivial
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 6000
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)] {m n : ℕ} (h : Poly (Alg k) m)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Ω" => Alg k
local notation "chart" => multiplierChartAlgebra (L:=L) h
local notation "Aₙ" => ↥(multiplierRing (chart) n)
local notation "loc" => algebraMap (Poly Ω m) (Localization.Away h)
local notation "pr" => multiplierSpec (multiplierGround (chart) n)
local notation "base" => multiplierSpec (V:=CommAlgCat.of L Ω) (W:=chart) (multiplierChartGround (L:=L) h)
local notation "up" A:arg => sheafCompose (Spec (.of A)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "T" r:arg => orderTraceDiagram ι ψ L r

theorem ambientSectionRank_below [Nontrivial (chart)] (odd : ringChar k ≠ 2) (r : Aₙ)
    (j : CompactificationOf (Over.mk ((pr) ≫ (base)))) (q : ℕ) (low : q < m+n) :
    multiplierCompactOrderRank ι ψ ((pr) ≫ (base)) j q ((T r) ⋙ up (Aₙ)) = 0 ∧
      ∀ et : Algebra.Etale (chart) (KummerSign.Cover ((loc) h)),
        let N := (up (chart)).obj (KummerSign.signSheaf ((loc) h) et (O))
        multiplierCompactOrderRank ι ψ ((pr) ≫ (base)) j q
          (((T r) ⋙ up (Aₙ)) ⋙ tensorRight ((etaleModuleInverseImage.{0,0} (O) (pr)).obj N)) = 0 := by
  let φ := multiplierGround (chart) n
  let c := (φ.comp (multiplierChartGround (L:=L) h)).toRingHom
  let : Algebra (chart) (Aₙ) := φ.toRingHom.toAlgebra
  let : Algebra Ω (Aₙ) := c.toAlgebra
  have eq : Spec.algebraMap Ω (Aₙ) = (pr) ≫ (base) :=
    multiplierSpec_comp (P:=CommAlgCat.of L Ω) (S:=chart) (A:=multiplierRing (chart) n) φ (multiplierChartGround (L:=L) h)
  have locft := multiplierGroundSpec_finiteType n (chart)
  have ft := multiplierChartGround_finiteType (L:=L) h
  have : LocallyOfFiniteType (Spec.algebraMap Ω (Aₙ)) := by
    rw [eq]; infer_instance
  have : Algebra.FiniteType Ω (Aₙ) := RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp this)
  have smooth : SmoothOfRelativeDimension (m+n) (Spec.algebraMap Ω (Aₙ)) := by
    rw [eq]; exact multiplierChart_ambientSmooth (L:=L) h n
  let : NeZero (2:Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  have unit : IsUnit ((loc) h) := IsLocalization.Away.algebraMap_isUnit h
  have nz : h≠0 := fun z ↦ unit.ne_zero (z ▸ map_zero (loc))
  have : IsDomain (chart) := Localization.Away.isDomain nz
  have : IsDomain (Aₙ) := Function.Injective.isDomain (multiplierCoordinates (chart) n).symm.toRingHom
    (multiplierCoordinates (chart) n).symm.injective
  exact smoothAffine_multiplierRanks_below ι ψ L Ω ((pr) ≫ (base)) eq (m+n) j odd r ((loc) h) unit q low

end DimensionGrowth.BettiPhaseGraph
