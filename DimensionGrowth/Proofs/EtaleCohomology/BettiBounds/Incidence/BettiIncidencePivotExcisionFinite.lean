/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidencePivotExcisionAdic
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceTransverseAbelian

/-! Reverse mixed exchange on the projective geometric generic hyperplane
for all abelian étale sheaves killed by an integer invertible in the field. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme MvPolynomial
open Stacks.ProjectiveCohomology Stacks.EtaleCohomology AlgebraicGeometry.SmallEtale Opposite

namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] (n m : ℕ) [NeZero m] (unit : IsUnit (m : k))
local notation "T" => MvPolynomial (Fin (n+1)) k
local notation "B" => Spec (.of T)
local notation "S" => AlgebraicGeometry.Proj (polyGrading k (n+1))

include unit in
/-- The transverse punctured-line comparison applies to every pivot of the
original projective incidence. -/
theorem projectivePivotExcisionAt_of_invertible : ProjectivePivotExcisionAt k n m := by
  intro j D a G ann hz q
  exact interceptOpen_higherBoundaryZero k (pivotCoefficientBase k n j) (projectiveChartSolvedCoefficient k j)
    m unit a G ann hz q

/-- The closed-section argument uses residue coefficients of order two
on the algebraic closure of each field of definition. -/
theorem binaryProjectivePivotExcision (odd : ringChar k ≠ 2) : ProjectivePivotExcisionAt k n 2 :=
  projectivePivotExcisionAt_of_invertible k n 2 (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd))

/-- Finite coefficients satisfying the invertibility condition have mixed
exchange along the generic projective hyperplane, with both spatial open
immersions and both hyperplane complements chosen by base change. -/
def projectiveGenericReverseExchangeIso (K : Type) [Field K] [Algebra (B).functionField K]
    [Algebra.IsSeparable (B).functionField K] {U Z : Scheme} (j : U ⟶ S) [IsOpenImmersion j]
    (i : Z ⟶ S) [IsClosedImmersion i] (ranges : Set.range j.base = (Set.range i.base)ᶜ)
    (L : Sheaf U.smallEtaleTopology Ab.{1}) (ann : m • 𝟙 L = 0) :=
  projectiveGenericReverseExchangeIso_of_pivots k n K m (projectivePivotExcisionAt_of_invertible k n m unit)
    j i ranges L ann

section Adic

variable (Q : BigEtaleSite.{0}) (Y : Q.Scheme) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (a : ℕ) (S₁ U₁ : Q.Scheme) (g : U₁ ⟶ S₁),
    ((AlgebraicGeometry.smallEtaleBaseChange Q g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (a + 1))))
      (SmallEtale.topology Q S₁.obj S₁.property) (SmallEtale.topology Q U₁.obj U₁.property)).IsRightAdjoint]
  [∀ (a : ℕ) (S₁ : Q.Scheme) (V : SmallEtale Q S₁.obj S₁.property),
    HasWeakSheafify ((SmallEtale.topology Q S₁.obj S₁.property).over V) (ModuleCat.{1} (ZMod (ℓ ^ (a + 1))))]
  [∀ a : ℕ, HasWeakSheafify (SmallEtale.topology Q Y.obj Y.property) (ModuleCat.{1} (ZMod (ℓ^(a+1))))]
  [IsNoetherian Y.obj]

/-- Every finite layer of an actual adic system has reverse exchange
over the same geometric generic parameter. The coefficient functor may be
the pullback to the geometric fiber followed by forgetting the scalar action. -/
def projectiveAdicGenericReverseExchangeIso (K : Type) [Field K] [Algebra (B).functionField K]
    [Algebra.IsSeparable (B).functionField K] {U Z : Scheme} (j : U ⟶ S) [IsOpenImmersion j]
    (i : Z ⟶ S) [IsClosedImmersion i] (ranges : Set.range j.base = (Set.range i.base)ᶜ)
    (L : LAdicSheaf Q Y ℓ)
    (G : Sheaf Y.obj.smallEtaleTopology (ModuleCat.{1} ℤ_[ℓ]) ⥤ Sheaf U.smallEtaleTopology Ab.{1})
    [G.Additive] (invertible : (ℓ : k) ≠ 0) (a : ℕ) :=
  letI : NeZero (ℓ ^ (a+1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  projectiveAdicGenericReverseExchangeIso_of_pivots k n Q Y ℓ K j i ranges L G a
    (projectivePivotExcisionAt_of_invertible k n (ℓ ^ (a+1))
      (by simpa only [Nat.cast_pow] using (isUnit_iff_ne_zero.mpr invertible).pow (a+1)))

end Adic
end DimensionGrowth.BettiIncidenceBaseChange
