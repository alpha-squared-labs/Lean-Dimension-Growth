/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientAnnihilator

/-! The upper bound of SGA 7 I, 4.2(i), applied to a sheaf killed
by a positive integer over an arbitrary ambient coefficient ring. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleSiteComparison
open Stacks.Cohomology.CoefficientLift
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
variable {R : Type} [CommRing R] {U : Scheme.{0}}
local notation "M" => ModuleCat.{0} R
local notation "Ab" => AddCommGrpCat.{1}
local notation "L" S:arg => sheafCompose (Scheme.smallEtaleTopology S) AddCommGrpCat.uliftFunctor.{1,0}
local instance nearbyTorsionHasExt (S : Scheme.{0}) : HasExt.{1} (Sheaf S.smallEtaleTopology Ab) := by
  let := Sheaf.locallySmall_of_small.{1,1,0,1,2} S.smallEtaleTopology Ab
  let := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} S.smallEtaleTopology Ab
  exact hasExt_of_enoughInjectives.{1} _

local instance nearbyTorsionPreservesSheafification (S : Scheme.{0}) : S.smallEtaleTopology.PreservesSheafification
    AddCommGrpCat.uliftFunctor.{1,0} := (smallEtaleCoefficientLiftProperties S).1
local instance nearbyTorsionPreservesInjectives (S : Scheme.{0}) : (L S).PreservesInjectiveObjects :=
  (smallEtaleCoefficientLiftProperties S).2

/-- The affine bound on standard spaces gives vanishing of module-valued
derived sections on every affine finite-type chart over a separably closed field. -/
theorem affineSections_zero_of_annihilator {Ω : Type} [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Spec (.of Ω)) [LocallyOfFiniteType f]
    (F : Sheaf X.smallEtaleTopology M) (N : ℕ) (pos : 0 < N) (ann : N • 𝟙 F = 0)
    (d q : ℕ) (dim : topologicalKrullDim X ≤ d) (high : d < q)
    (spaces : ∀ e, 0 < e → e ≤ d → (Spec (.of (MvPolynomial (Fin e) Ω))).etaleCohomologicalDimension ≤ e) :
    IsZero ((((sheafSections X.smallEtaleTopology M).obj (op (baseObject X))).rightDerived q).obj F) := by
  obtain ⟨e, he, π, hπ, _⟩ := finiteProjection_to_affineSpace f d dim
  let S := Spec (.of (MvPolynomial (Fin e) Ω))
  let G := (EtaleBaseChange.push π R).obj F
  let P := EtaleBaseChange.push π R
  have : P.Additive := P.additive_of_preserves_binary_products
  have cd : S.etaleCohomologicalDimension ≤ e := by
    by_cases h : e = 0
    · subst e
      exact (affineZeroSpace_cohomologicalDimension Ω).le
    · exact spaces e (Nat.pos_of_ne_zero h) he
  have := (S.etaleCohomologicalDimension_le_iff e).mp cd
    ((L S).obj (underlyingAbelian G)) (coefficientAnnihilator_liftedTorsion G N pos (coefficientAnnihilator_map P ann)) q
    (by exact_mod_cast he.trans_lt high)
  let sections := (EndpointOrthogonality.geometricModuleDerivedSections F q).addCommGroupIsoToAddEquiv
  let lift := sheafHUliftAddEquiv.{0,0,1,1} X.smallEtaleTopology (underlyingAbelian F) q
  exact ModuleCat.isZero_iff_subsingleton.mpr
    ((sections.trans (lift.trans (finiteProjection_liftedCohomology π F q))).injective.subsingleton)

variable {X Z : Scheme.{0}} (j : U ⟶ X) [IsAffineHom j] (i : Z ⟶ X)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (g : U ⟶ Spec (.of Ω))
  [LocallyOfFiniteType g]

include g in
/-- The Noether normalization step of 0F0V for the nearby cycles in 4.2(i).
Only affine spaces of positive dimension at most n need the numerical bound. -/
theorem nearby_zero_of_annihilator (coeff : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (N : ℕ) (pos : 0 < N) (ann : N • 𝟙 coeff = 0) (n q : ℕ)
    (dim : topologicalKrullDim U ≤ n) (high : n < q)
    (spaces : ∀ d, 0 < d → d ≤ n → (Spec (.of (MvPolynomial (Fin d) Ω))).etaleCohomologicalDimension ≤ d) :
    IsZero ((nearby (R := R) j i coeff).homology q) := by
  apply nearby_zero_of_affine_bound j i coeff q
  intro W ha hd
  let : IsAffine W.left := ha
  let G := (arithmeticPullback j M).obj coeff
  let H := (arithmeticPullback W.hom M).obj G
  have h := coefficientAnnihilator_map (arithmeticPullback j M) ann
  have hw := coefficientAnnihilator_map (arithmeticPullback W.hom M) h
  exact (affineSections_zero_of_annihilator (X := W.left) (W.hom ≫ g) H N pos hw n q
    (hd.trans dim) high spaces).of_iso (EtaleSlice.etaleObjectCohomology W G q)

end DimensionGrowth.EtaleNearbyCycles
