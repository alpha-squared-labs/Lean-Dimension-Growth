/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonSchemePointCount
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneFiniteMonodromyCompanions
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RationalPointsDegreeOne
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTracePow

/-! Arithmetic point terms for the trivial rank-one representation on
the projective scheme cut out by the original homogeneous equations. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Matrix Stacks.EtaleCohomology
namespace DimensionGrowth.Marmon

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The rational points parameterizing the ℓ-adic point terms are the
degree-one closed points of the actual projective fibre. -/
theorem projectiveDegreeOne_count {k : Type} [Field k] [Fintype k] {n r : ℕ}
    (fs : Fin r → Poly k n) (ds : Fin r → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i)) :
    Nat.card {x : closedPoints (AlgebraicGeometry.Proj (Katz.quotientPieces (equationsIdeal k fs ds hom))) //
      residueDegree (projectiveProjection k fs ds hom) x.val = 1} = (projectiveLocus fs).ncard :=
  (Nat.card_congr (rationalPointsEquivDegreeOne (projectiveProjection k fs ds hom)).symm).trans
    (projectiveRationalSections_count fs ds hom)

/-- The trivial rank-one representation has the arithmetic companions
and the pointwise purity required by Stacks 03VH at every embedding. -/
theorem trivialLine_deligneConclusions {G P : Type*} [Group G] [TopologicalSpace G]
    {K : Type} [Field K] [CharZero K] (Fr : P → G) (p : ℕ) (ι : K →+* ℂ) :
    HasDeligneConclusions Fr p ι (1 : G →* GL (Fin 1) K) := by
  let π : G →* Unit := 1
  let χ : Unit →* K := 1
  have eq : ((GeneralLinearGroup.scalar (Fin 1)).comp χ.toHomUnits).comp π = (1 : G →* GL (Fin 1) K) := by
    ext g
    simp [π, χ]
  rw [← eq]
  exact Deligne.finiteCharacter_deligneConclusions π continuous_const χ Fr p ι

variable (B : BigEtaleSite.{0}) (Y : B.Scheme) {ℓ : ℕ} [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S), ((smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{1} (ZMod (ℓ ^ (n+1)))) (SmallEtale.topology B S.obj S.property)
    (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [IsNoetherian Y.obj] [ConnectedSpace Y.obj] {k : Type} [Field k] [Fintype k]
  (f : Y.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint Y.obj)
local notation "ρ" => (1 : EtaleFundamentalGroup Y.obj x →* GL (Fin 1) ℚ_[ℓ])
local notation "F" => LAdicSheaf.representationSheaf B Y x (ρ) continuous_const

/-- Every power of Frobenius on the rational stalk of the trivial
representation sheaf has trace one, including at nonrational points. -/
theorem trivialLine_closedPointTrace (v : closedPoints Y.obj) (m : ℕ) :
    LinearMap.trace ℚ_[ℓ] _ (LAdicSheaf.rationalStalkFrobenius B Y ℓ (F) v.val
      (finite_residueField f v.val v.property) ^ m) = 1 := by
  rw [trace_rationalStalkFrobenius_representationSheaf_pow B Y x f (ρ) continuous_const]
  simp

/-- The point side of the rational ℓ-adic trace formula is the number
of scheme-valued rational sections over the original field. -/
theorem trivialLine_pointSum [QuasiCompact f] :
    ∑ᶠ (v : closedPoints Y.obj) (_ : residueDegree f v.val = 1),
      LinearMap.trace ℚ_[ℓ] _ (LAdicSheaf.rationalStalkFrobenius B Y ℓ (F)
        v.val (finite_residueField f v.val v.property)) = (Nat.card (EtaleSections f) : ℚ_[ℓ]) := by
  classical
  have := finite_rationalPoints f
  let := Fintype.ofFinite (rationalPoints f)
  rw [finsum_residueDegree_eq_one_eq_sum f]
  have atPoint (v : closedPoints Y.obj) := trivialLine_closedPointTrace B Y (ℓ := ℓ) f x v 1
  simp only [pow_one] at atPoint
  simp only [atPoint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  change (Fintype.card (rationalPoints f) : ℚ_[ℓ]) = (Nat.card (rationalPoints f) : ℚ_[ℓ])
  rw [Nat.card_eq_fintype_card]

section Fibre
variable {n r : ℕ} (fs : Fin r → Poly k n) (ds : Fin r → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
local notation "D" => AlgebraicGeometry.Proj (Katz.quotientPieces (equationsIdeal k fs ds hom))
local notation "fD" => projectiveProjection k fs ds hom

local instance fibreNoetherian : IsNoetherian (D) := by
  have : IsLocallyNoetherian (D) := LocallyOfFiniteType.isLocallyNoetherian (fD)
  have : CompactSpace (D) :=
    ⟨by simpa using QuasiCompact.isCompact_preimage (f := fD) Set.univ isOpen_univ isCompact_univ⟩
  exact {}

variable (present : B.Contains (AlgebraicGeometry.Proj (Katz.quotientPieces (equationsIdeal k fs ds hom))))
  [ConnectedSpace (AlgebraicGeometry.Proj (Katz.quotientPieces (equationsIdeal k fs ds hom)))]
  (y : GeometricPoint (AlgebraicGeometry.Proj (Katz.quotientPieces (equationsIdeal k fs ds hom))))
local notation "YD" => B.obj (D) present
local notation "τ" => (1 : EtaleFundamentalGroup (D) y →* GL (Fin 1) ℚ_[ℓ])
local notation "FD" => LAdicSheaf.representationSheaf B (YD) y (τ) continuous_const

/-- On a connected projective fibre, the sum of local ℓ-adic Frobenius
traces in 03V2 equals the original homogeneous-coordinate point count. -/
theorem projectiveAdicPointSum :
    ∑ᶠ (v : closedPoints (D)) (_ : residueDegree (fD) v.val = 1),
      LinearMap.trace ℚ_[ℓ] _ (LAdicSheaf.rationalStalkFrobenius B (YD) ℓ (FD)
        v.val (finite_residueField (fD) v.val v.property)) = ((projectiveLocus fs).ncard : ℚ_[ℓ]) := by
  rw [trivialLine_pointSum B (YD) (fD) y, projectiveRationalSections_count fs ds hom]

end Fibre
end DimensionGrowth.Marmon
