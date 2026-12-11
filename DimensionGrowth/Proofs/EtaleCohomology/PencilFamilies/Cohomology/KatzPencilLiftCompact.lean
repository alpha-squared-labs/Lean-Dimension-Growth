/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzPencilCoefficientLift
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzGeometricCompactReduction

public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleSpecialization EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n r : ℕ} (P : ProjectivePencil k n r)
variable {R : Type} [CommRing R] [Algebra ℤ_[2] R]
local notation "I" => Ideal.span ({(2:R)} : Set R)
local notation "S" => R ⧸ (I)
local notation "q" => algebraMap R (S)
local notation "red" θ:arg => (q).toMonoidHom.compAddChar θ
variable [maximal : Ideal.IsMaximal (Ideal.span ({(2:R)} : Set R))]
local instance : Field (S) := Ideal.Quotient.field (I)
local instance : CharP (S) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
  change (Ideal.Quotient.mk (I)) (2:R) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))

variable [fin : Finite (R ⧸ Ideal.span ({(2 : R)} : Set R))]
include maximal fin in
/-- The same uniform wild bound now gives top compact vanishing over every
finite binary precision whose residue character is nontrivial. -/
theorem residualTopVanishes.finiteTwistedLine (all : P.residualTopVanishes)
    (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] [NeZero (2 : K)] (i level a : ℕ)
    (ann : (2:R)^a = 0) (θ : AddChar k R) (nt : red θ ≠ 1) :
    let f : Spec (.of (Polynomial K)) ⟶ Spec (.of (Polynomial k)) := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
    Subsingleton ((fourierCompactModuleFunctor (parameterLineChart K) R 2).obj
      ((arithmeticPullback f (ModuleCat.{0} R)).obj (P.finiteTwistedSheaf i level R θ))) := by
  let f : Spec (.of (Polynomial K)) ⟶ Spec (.of (Polynomial k)) := Spec.map
    (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
  let := lineProper K
  have van := @residualTopVanishes.atCharacter k _ _ n r P all K _ _ _ (R ⧸ (I))
    (Ideal.Quotient.field (I)) fin (inferInstance : CharP (R ⧸ (I)) 2) level i (red θ) nt
  let c := P.finiteTwistedSheaf_cokernelTwo i level θ
  apply geometricCompactTwo_of_residue (lineBase K) (lineDimension K).le (parameterLineChart K) f
    (q) (P.finiteTwistedSheaf i level R θ) _ c a ann
  exact van

end DimensionGrowth.Katz.ProjectivePencil
