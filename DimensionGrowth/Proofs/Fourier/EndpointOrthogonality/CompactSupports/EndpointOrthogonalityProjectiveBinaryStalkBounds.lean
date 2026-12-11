/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFiniteCoefficientDevissage
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineHigherUniverse

/-! On the projective family a bound for just the mod-two stalk controls
every finite binary precision in the same cohomological degree. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
variable {X Y : Scheme.{0}} (p : X ⟶ Y) {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)
local notation "C" => constantSheaf X.smallEtaleTopology Ab
local notation "Sh" Z:arg => Sheaf (Scheme.smallEtaleTopology Z) Ab
local notation "P" => abelianEtalePush p
local notation "Φ" => (Scheme.pointSmallEtale s).sheafFiber (A := Ab)
local notation "D" => (P).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
local notation "homol" d:arg => DerivedCategory.homologyFunctor (Sh Y) (d : ℤ)
local notation "F" d:arg => (C) ⋙ DerivedCategory.Plus.singleFunctor (Sh X) 0 ⋙ (D) ⋙ (homol d) ⋙ (Φ)

private theorem stalkSequence_exact (d : ℕ) (S : ShortComplex Ab) (seq : S.ShortExact) :
    (S.map (F d)).Exact := by
  let q := seq.map_of_exact (C)
  let T := (D).mapTriangle.obj (boundedLocalizationTriangle q)
  have mem := (D).map_distinguished _ (boundedLocalizationTriangle_distinguished q)
  exact (DerivedCategory.HomologySequence.exact₂ T mem (d : ℤ)).map (Φ)

local notation "Z" n:arg => AddCommGrpCat.of (ZMod (2 ^ n))
local notation "H" d:arg N:arg => (Φ).obj (((P).rightDerived d).obj ((C).obj N))

private theorem transferBound {A B : Ab} (e : A ≅ B) (b : ℕ) :
    (Finite A ∧ Nat.card A ≤ b) ↔ (Finite B ∧ Nat.card B ≤ b) := by
  let h := e.addCommGroupIsoToAddEquiv.toEquiv
  exact and_congr h.finite_iff (by rw [Nat.card_congr h])

/-- The same-degree mod-two upper bound controls the actual projective stalk
at all precisions, including higher stalks which vanish modulo two. -/
theorem projectiveBinaryStalk_bound (d b : ℕ)
    (binary : Finite (H d (Z 1)) ∧ Nat.card (H d (Z 1)) ≤ b) (n : ℕ) :
    Finite (H d (Z n)) ∧ Nat.card (H d (Z n)) ≤ b ^ n := by
  let : (Φ).Additive := (Φ).additive_of_preserves_binary_products
  have e (a : ℕ) : (F d).obj (Z a) ≅ H d (Z a) :=
    (Φ).mapIso (Deligne.boundedRightDerivedIso (P) ((C).obj (Z a)) d)
  exact (transferBound (e n) _).mp (binaryDevissage_card (F d) (stalkSequence_exact p s d) b
    ((transferBound (e 1) b).mpr binary) n)

end DimensionGrowth.EndpointOrthogonality
