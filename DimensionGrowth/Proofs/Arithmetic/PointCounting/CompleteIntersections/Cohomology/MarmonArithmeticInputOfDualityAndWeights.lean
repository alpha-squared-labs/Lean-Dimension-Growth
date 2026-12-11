/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonFiniteTateAndCupLaws
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonWeilWeight

/-! The arithmetic input to Marmon's count from finite geometric
duality and the weight inequality of Weil II on the given scheme. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections Stacks.Frobenius
namespace DimensionGrowth.Marmon
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 900000

/-- The top finite group of each connected smooth proper variety over
the given geometric field, at each binary precision. -/
def ProperBinaryTopCount (K : Type) [Field K] : Prop :=
  ∀ {Y : Scheme.{0}} (g : Y ⟶ Spec (.of K)) [IsProper g] (d : ℕ)
    [SmoothOfRelativeDimension d g] [ConnectedSpace Y] (a : ℕ),
    let U := constantModuleSheaf (ZMod (2^(a+1))) Y.smallEtaleTopology
    Nonempty (Ext U U (2*d) ≃+ ZMod (2^(a+1)))

/-- Weil II on proper schemes over odd finite fields at the fixed
complex embedding and with their own geometric Frobenius. -/
def ProperArithmeticWeights (ι : ℚ_[2] →+* ℂ) : Prop :=
  ∀ (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj]
    {k : Type} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k)) [IsProper f]
    (p q : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^q), 2 ≠ p →
      ArithmeticWeilWeightBound B X f (Alg k) p q card ι

section Fibre
variable {n r b : ℕ} {k : Type} [Field k] [Fintype k]
    (ds : Fin r → Fin (b+1)) (fs : Fin r → Poly k n) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
local notation "π" => projectiveProjection k fs (fun i ↦ (ds i).val) hom
local notation "Z" => (Arrow.mk (π)).left
local notation "site" => BigEtaleSite.ofSet ({Z} : Set Scheme.{0})
local notation "X" => (site).obj (Z) (BigEtaleSite.contains_ofSet _ (Set.mem_singleton (Z)))
local instance : IsNoetherian (Z) := by
  have : IsLocallyNoetherian (Z) := LocallyOfFiniteType.isLocallyNoetherian (π)
  have : CompactSpace (Z) := QuasiCompact.compactSpace_of_compactSpace (π)
  exact {}

/-- On the arithmetic polynomial fibre the middle weight uses the
constant tower's established local weight zero and realizability. -/
theorem projectiveMiddleWeight_of_weil (p q : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^q) (P : projectiveConstantLevelsPerfect ds fs hom)
    (ι : ℚ_[2] →+* ℂ) (bound : ArithmeticWeilWeightBound (site) (X) (π) (Alg k) p q card ι) :
    projectiveMiddleWeight ds fs hom p q card P ι := by
  let := projectiveRationalCohomology_finite ds fs hom p q card P (↑(n-r-1) : ℤ)
  exact geometricWeightZero_rootNorm (site) (X) (π) (Alg k) p q card ι
    (LAdicSheaf.constantSystem (site) (X) 2) bound (constantTower_isLisse (site) (X))
    (constantTower_pointwiseWeightZero (site) (X) (π) (p^q) ι)
    (constantTower_isIotaRealizable (site) (X) (π) ι) (n-r-1)
end Fibre

/-- On every fibre entering the affine point estimate, the same
geometric inputs yield equivariant low-degree restriction and cup
duality. The Weil II bound acts on that fibre's rational constant tower. -/
theorem arithmeticFamilyInput_of_duality_weights (ι : ℚ_[2] →+* ℂ)
    (dual : ∀ (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)], OpenBinaryDualityInputs K)
    (top : ∀ (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)], ProperBinaryTopCount K)
    (weights : ProperArithmeticWeights ι) : ArithmeticFamilyInput ι := by
  intro n r b room dim ds positive codim quad k _ _ prime large fs degrees sep expected smooth
  dsimp only
  intro rel integral pt P
  let hom := fun i ↦ (degrees i).2
  let f := projectiveProjection k fs (fun i ↦ (ds i).val) hom
  let g := pullback.snd f (specAlgebraMap k (Alg k))
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  have card := prime.trans (pow_one (ringChar k)).symm
  have odd : ringChar k ≠ 2 := ne_of_gt ((le_max_left 2 b).trans_lt large)
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  have : IsIntegral (fieldBaseChange (Over.mk f) (Alg k)) := GeometricallyIntegral.isIntegral_of_subsingleton g
  apply projectiveCupLaws_of_binaryInputs ds fs hom (dual (Alg k)) room codim
    (fun i ↦ (degrees i).1) expected pt (ringChar k) 1 card P ι
  · exact top (Alg k) g (n-r-1)
  · apply projectiveMiddleWeight_of_weil
    let Z := (Arrow.mk f).left
    let B := BigEtaleSite.ofSet ({Z} : Set Scheme.{0})
    let X := B.obj Z (BigEtaleSite.contains_ofSet _ (Set.mem_singleton Z))
    have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
    have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace f
    have : IsNoetherian Z := {}
    have : IsNoetherian X.obj := inferInstanceAs (IsNoetherian Z)
    exact weights B X f (ringChar k) 1 card odd.symm

end DimensionGrowth.Marmon
