/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationGraphMarked
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationGraphTower

/-! Transport on the marked chart between the constant signed graph with
phase `cX` and the scaled relative signed graph with phase `X`. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.ScalarDilation
open DimensionGrowth.Fourier BettiIncidenceBaseChange Deligne BettiPhaseGraph
  KummerSign EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {k R : Type} [Field k] [Fintype k] [CommRing R] [Algebra k R] {n : ℕ} (A : Phase k 0 n)
    (α : Alg k →+* R) (c : Rˣ) (d : ℕ)
local notation "x₀" => (0:Fin 2).natAdd n
local notation "x₁" => (1:Fin 2).natAdd n
local notation "S" => markedChartRing R (x₁)
local notation "loc" => algebraMap (Poly R (n+2)) (S)
local notation "ground" => algebraMap R (S)
local notation "r" => (loc) (X (x₀))
local notation "w" => (loc) (X (x₁))
local notation "π" => markedChartStructure R (x₁)
local notation "o" => markedChartOpen R (x₁)
local notation "sp" h:arg => Spec.map (CommRingCat.ofHom h)
local notation "graph₀" => graph (A.domain 0) (A.value 0) (A.unit 0)
local notation "old" => ((canonicalSupportCut (Alg k) (graph₀) d).pull (sp (MvPolynomial.map (σ:=Fin (n+2)) α))).pull (o)
local notation "new" => (relativeGraphCut A α c d).pull (o)
variable [Nontrivial (markedChartRing R ((1:Fin 2).natAdd n))] [IsNoetherian (Spec (.of (markedChartRing R ((1:Fin 2).natAdd n))))]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (et : Algebra.Etale (markedChartRing R ((1:Fin 2).natAdd n)) (KummerSign.Cover
      (algebraMap (Poly R (n+2)) (markedChartRing R ((1:Fin 2).natAdd n)) (MvPolynomial.X ((1:Fin 2).natAdd n)))))
    (B : BigEtaleSite.{0}) (hB : B.Contains (Spec (.of R)))
local notation "Z" => B.obj (Spec (.of R)) hB
local notation "O" => ↥(characterOrder ι ψ)
local notation "τ" => SmallEtale.topology B (Z).obj (Z).property
local notation "ab" => sheafCompose (τ) (forget₂ (ModuleCat.{1} (O)) AddCommGrpCat.{1})
local notation "C₀" J:arg i:arg => selectedOrderCohomology ((ground) (c:R)*(r)) (w) (old) ι ψ et B (Z) (π) J i
local notation "C₁" J:arg i:arg => selectedOrderCohomology (r) (w) (new) ι ψ et B (Z) (π) J i

include odd et in
/-- An isomorphism of the entire cohomology diagrams in any two chosen
compactifications, simultaneously respecting all changes of precision. -/
def markedGraphSelectedCohomologyIso (J K : CompactificationOf (Over.mk (π))) (i : ℕ) : C₀ J i ≅ C₁ K i := by
  let h := markedGraphScaleMap n (↑c⁻¹ : R)
  have base (a : k) : h (algebraMap k (S) a) = algebraMap k (S) a := by
    rw [IsScalarTower.algebraMap_apply k R (S)]
    exact markedGraphScaleMap_base n (↑c⁻¹ : R) _
  have phase : h ((ground) (c:R) * (r)) = (r) := by
    change markedGraphScaleMap n (↑c⁻¹ : R) _ = _
    rw [map_mul,markedGraphScaleMap_base,markedGraphScaleMap_apply]
    simp only [graphScaleMap,eval₂Hom_X',ite_true,map_mul]
    change (ground) (c:R) * ((ground) (↑c⁻¹ : R) * (r)) = (r)
    rw [← mul_assoc,← map_mul]
    simp
  have unit : h (w) = (w) := by rw [show h (w) = (loc) (graphScaleMap n (RingHom.id R) (↑c⁻¹ : R) (X (x₁))) from markedGraphScaleMap_apply ..,graphScaleMap_kummer]
  have mask : (old).pull (sp h) = (new) := markedGraphScaleMap_cut n α (↑c⁻¹ : R) _
  let e := graphSelectedCohomology_cartesian h base _ _ _ _ phase unit et et (old) ι ψ odd B (Z) (π) (π)
    (markedGraphScaleMap_square n c⁻¹) J K i
  exact mask ▸ e

include odd et in
/-- Finite local constancy of every constant-graph row with phase `cX`
gives finite local constancy of that same row in the scaled graph model. -/
theorem markedGraphSelectedCohomology_lisse (J K : CompactificationOf (Over.mk (π))) (i : ℕ)
    (lisse : ∀ a, isFiniteLocallyConstantAbelianSheaf.{0,1,1} (τ) ((ab).obj ((C₀ J i).obj a))) :
    ∀ a, isFiniteLocallyConstantAbelianSheaf.{0,1,1} (τ) ((ab).obj ((C₁ K i).obj a)) := by
  intro a
  let e := markedGraphSelectedCohomologyIso A α c d ι ψ odd et B hB J K i
  exact ObjectProperty.prop_of_iso _ ((ab).mapIso (e.app a)) (lisse a)

end DimensionGrowth.ScalarDilation
