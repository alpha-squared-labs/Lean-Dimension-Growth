/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonConstantTowerFibre
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonDegreeZero

/-! The first binary group and the rational group of the constant
geometric tower on the projective scheme of the given equations. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.InverseSystem Stacks.Frobenius StacksDraft.Perfect
namespace DimensionGrowth.Marmon
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
  SmoothFrobenius.additive SmoothFrobenius.moduleSpace

variable {n r b : ℕ} {k : Type} [Field k] [Fintype k]
    (ds : Fin r → Fin (b+1)) (fs : Fin r → Poly k n) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
local notation "π" => projectiveProjection k fs (fun i ↦ (ds i).val) hom
local notation "Z" => (Arrow.mk (π)).left
local notation "site" => BigEtaleSite.ofSet ({Z} : Set Scheme.{0})
local notation "X" => (site).obj (Z) (BigEtaleSite.contains_ofSet _ (Set.mem_singleton (Z)))
local notation "d" => n-r-1
local notation "j" => CompactificationOf.ofProper (π)

local instance : IsNoetherian (Z) := by
  have : IsLocallyNoetherian (Z) := LocallyOfFiniteType.isLocallyNoetherian (π)
  have : CompactSpace (Z) :=
    ⟨by simpa using QuasiCompact.isCompact_preimage (f := (π)) Set.univ isOpen_univ isCompact_univ⟩
  exact {}

local notation "F" => LAdicSheaf.constantSystem (site) (X) 2
local notation "C_" a => compactSupportFrobeniusCohomology (ZMod (2^(a+1))) (π) (j) (Alg k)
  (LAdicSheaf.levelComplex (site) (X) 2 (F) a)
local notation "rational" i => LAdicSheaf.rationalGeometricCompactlySupportedCohomology
  (site) (X) 2 (π) (j) (Alg k) (F) i

omit [Fintype k] in
/-- In degree zero the geometric compact group of the actual constant
tower is one free coefficient line at every binary precision. -/
@[no_expose] def projectiveConstantTowerDegreeZero [GeometricallyIntegral (π)] (a : ℕ) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod (2^(a+1)))) 0).obj
      (DerivedCategory.Plus.ι.obj (C_ a))) ≃ₗ[ZMod (2^(a+1))] ZMod (2^(a+1)) := by
  let Y := fieldBaseChange (Over.mk (π)) (Alg k)
  let g : Y ⟶ Spec (.of (Alg k)) := pullback.snd (π) (specAlgebraMap k (Alg k))
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton g
  let e := (properConstantTowerCohomology (K := Alg k) (site) (X) (π) a 0).trans
    (constantH0Equiv Y (ZMod (2^(a+1))))
  exact LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap _) e.bijective

/-- At first precision, the actual compact group of the constant
arithmetic tower is the middle stalk of the universal parameter sheaf. -/
@[no_expose] def projectiveConstantTowerBinary
    (bc : CohomologyCommutesWithBaseChange.{0,0} (universalProjection (n := n) ds)) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 2)) ((d : ℕ) : ℤ)).obj
      (DerivedCategory.Plus.ι.obj (C_ 0))) ≃ₗ[ZMod 2] middleStalk ds fs := by
  let e : _ ≃+ middleStalk ds fs :=
    (properConstantTowerCohomology (K := Alg k) (site) (X) (π) 0 (d)).trans
      (middleStalkArithmeticFibreIso ds fs hom bc).addCommGroupIsoToAddEquiv.symm
  exact LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap 2) e.bijective

/-- A complex realization of the actual rational middle group suffices
for the integral middle comparison. The binary comparison is obtained
from the same tower by proper base change on the universal family. -/
theorem integralMiddle_of_constantTower {points : ℕ}
    {H : SmoothFrobenius (Fintype.card k) (d) points}
    (p q : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^q)
    (perfect : ∀ a : ℕ, IsPerfect (DerivedCategory.Plus.ι.obj (C_ a)))
    (bc : CohomologyCommutesWithBaseChange.{0,0} (universalProjection (n := n) ds))
    (ι : ℚ_[2] →+* ℂ)
    (complex : H.H (d) ≃ₗ[ℂ] (ModuleCat.extendScalars.{0,0,1} ι).obj (rational ((d : ℕ) : ℤ))) :
    Nonempty (IntegralMiddle.{1} ds fs H) := by
  let tower := LAdicSheaf.geometricPerfectTower (site) (X) 2 (π) (j) (Alg k) p q card (F)
    (constantTowerLevel_powExact (site) (X)) perfect
  let e := geometricTowerRationalIso (site) (X) (π) (j) (Alg k) p q card (F)
    (constantTowerLevel_powExact (site) (X)) perfect ((d : ℕ) : ℤ)
  exact integralMiddle_of_perfectTower tower ι
    (complex.trans ((ModuleCat.extendScalars.{0,0,1} ι).mapIso e).toLinearEquiv)
    (projectiveConstantTowerBinary ds fs hom bc)

end DimensionGrowth.Marmon
