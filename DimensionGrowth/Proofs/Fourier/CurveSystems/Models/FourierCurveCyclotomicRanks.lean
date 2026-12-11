/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveCohomologyDeckRanks
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveCohomologyDeckRanks
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCyclotomicResidualRanks
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalJacobianCharpoly

/-! Geometric first cohomology has equal residual multiplicities for
characters of the same order in an odd cyclic deck action. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.Curves Module
open CurveGraph Stacks.AbelianGroup TensorProduct
open scoped TensorProduct
namespace DimensionGrowth.Fourier
open EtaleCompactSections
set_option quotPrecheck false
variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] {C : Scheme.{0}}
    (f : C ⟶ Spec (.of K)) [IsCurve K f] [Smooth f] [IsProper f] (dim : topologicalKrullDim C ≤ 1)
    (b : C ≅ C) (w : b.hom ≫ f = f)
variable {S : Type} [Field S] [Finite S] [CharP S 2]
local notation "B" => ZMod 2
local instance cycloTateBinaryAlgebra : Algebra ℤ_[2] (B) := (PadicInt.toZModPow (p:=2) 1).toAlgebra
local instance cycloResidueBinaryAlgebra : Algebra (B) S := (ZMod.castHom (by decide : 2 ∣ 2) S).toAlgebra
local instance cycloTateResidueAlgebra : Algebra ℤ_[2] S := ((algebraMap (B) S).comp (algebraMap ℤ_[2] (B))).toAlgebra
local instance cycloTateScalarTower : IsScalarTower ℤ_[2] (B) S := IsScalarTower.of_algebraMap_eq' rfl
local notation "J" => tateModule (picardDegreeZero K f dim) 2
local notation "T" => tateModuleMap 2 (picardDegreeZeroPullback f dim b.hom w)
local notation "H" => binaryOrdinaryFirst C
local notation "D" => binaryOrdinaryFirstPullback b
include w dim in
/-- On the actual smooth proper covering curve, all primitive characters
of each divisor of an odd deck period have equal multiplicity in mod-two
first cohomology extended to any finite binary field. -/
theorem ordinaryFirstCyclotomicRanks {m n : ℕ} (hm : 1 < m) (odd : Odd m)
    (period : (CategoryTheory.End.of b.hom)^m = 1) (hn : 0 < n) (divides : n ∣ m)
    {x y : S} (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n) :
    finrank S (Module.End.eigenspace ((D).baseChange S) x) =
      finrank S (Module.End.eigenspace ((D).baseChange S) y) := by
  have unit : IsUnit (2:K) := isUnit_iff_ne_zero.mpr (NeZero.ne _)
  obtain ⟨free,finite⟩ := module_free_finite_tateModule_picardDegreeZero f dim 2 unit
  obtain ⟨P,hP⟩ := exists_rationalJacobianCharpoly f dim b.hom w
  obtain ⟨u,eq⟩ := exists_equivariantOrdinaryTateFibre f dim b w S
  have compare := periodicBinaryCyclotomicRanks (T) hm odd
    (jacobianTateMap_pow_eq_one f dim b.hom w 2 period) hn divides hx hy P (hP 2 unit)
  exact (intertwinedRank u _ _ eq x).symm.trans (compare.trans (intertwinedRank u _ _ eq y))
end DimensionGrowth.Fourier
