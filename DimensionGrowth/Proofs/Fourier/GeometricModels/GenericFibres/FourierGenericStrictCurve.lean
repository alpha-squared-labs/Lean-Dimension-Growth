/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteModelCurveFibres
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictLocalNeighbourhoodLimit
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleAffineGeometricResidue
public import StacksFrontier.AlgebraicGeometry.ComponentMultiplicity.Basic

/-! The strict localization at the generic point of a reduced irreducible base
is a separably closed field. For a finite surface model this computes the
ordinary cohomology of the scheme on the right hand side of Stacks 03Q9. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {X : Scheme.{0}} [IsReduced X] [IrreducibleSpace X]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (gen : s default = genericPoint X)
local notation "G" => etaleCartierRingGerm s

include gen in
/-- On each pointed étale neighbourhood of the generic point, the ordinary
local ring at the lift is a field, even for disconnected neighbourhoods. -/
theorem fourierGenericEtaleChart_isField (U : X.Etale) (u : (Scheme.pointSmallEtale s).fiber.obj U) :
    IsField (U.left.presheaf.stalk (u.left (default : Spec (.of Ω)))) := by
  have : Etale U.hom := U.prop
  have : IsReduced U.left := Scheme.Hom.isReduced_of_smooth (Y := X) U.hom
  let x := u.left (default : Spec (.of Ω))
  have image_eq : U.hom x = genericPoint X := (congrArg (fun k : Spec (.of Ω) ⟶ X ↦ k default) (Over.w u)).trans gen
  apply isField_stalk_of_isMax
  intro y hy
  have spec : y ⤳ x := hy
  have same : U.hom y = genericPoint X :=
    ((show U.hom y ⤳ genericPoint X from image_eq ▸ spec.map U.hom.continuous).antisymm (genericPoint_specializes (α := X) (U.hom y))).eq
  exact ((U.hom.isDiscrete_preimage_singleton (genericPoint X)).eq_of_specializes spec same image_eq).le

include gen in
/-- The geometric étale structure-ring germ over the generic point is a
field. Any nonzero representative is already a unit on a pointed chart. -/
theorem fourierGenericGeometricGerm_isField : IsField G := by
  have : Nontrivial G := (geometricGermEvaluation s).domain_nontrivial
  refine ⟨exists_pair_ne G, mul_comm, fun {b} nz ↦ ?_⟩
  obtain ⟨U,aff,u,a,rfl⟩ := affineRingGermRepresentative s (etaleRingSections X) b
  let g := U.left.presheaf.germ ⊤ (u.left (default : Spec (.of Ω))) trivial
  have na : g a ≠ 0 := fun eq ↦ nz
    (((etaleRingGerm_eq_of_zariski s U u a 0) (eq.trans (map_zero g.hom).symm)).trans (map_zero _))
  obtain ⟨t,ht⟩ := (fourierGenericEtaleChart_isField s gen U u).mul_inv_cancel na
  have unit := etaleRingGerm_isUnit_of_zariski s U u a (IsUnit.of_mul_eq_one t ht)
  exact ⟨↑unit.unit⁻¹, unit.unit.mul_inv⟩

include gen in
/-- The residue of the strict local field is separably closed by Hensel
lifting. As the maximal ideal is zero, this holds for the germ itself. -/
theorem fourierGenericGeometricGerm_isSepClosed :
    let := (fourierGenericGeometricGerm_isField s gen).toField
    IsSepClosed G := by
  let := (fourierGenericGeometricGerm_isField s gen).toField
  have : IsSepClosed (IsLocalRing.ResidueField G) := geometricGerm_residue_isSepClosed s
  let e := RingEquiv.ofBijective (IsLocalRing.residue G)
    ⟨RingHom.injective _, Ideal.Quotient.mk_surjective⟩
  exact IsSepClosed.of_ringEquiv e.symm

variable {A : Type} [CommRing A] [IsDomain A] {K : Type} [Field K] [NeZero (2 : K)]
    (b : Spec (.of A) ⟶ Spec (.of K)) {T : Scheme.{0}} (p : T ⟶ Spec (.of A[X])) [IsFinite p]
    (t : Spec (.of Ω) ⟶ Spec (.of A)) (generic : t default = genericPoint (Spec (.of A)))
local notation "r" => p ≫ Spec.map (CommRingCat.ofHom (C : A →+* A[X]))

include b generic in
/-- At the generic point the strict local base change used by the stalk
formula has no binary-power cohomology above one, for arbitrary coefficients. -/
theorem fourierFiniteModel_strictGenericBinaryBound (a : ℕ) :
    FourierAnnihilatorBound (strictFibreCone t (r)).pt (2^a) 1 := by
  let E := etaleCartierRingGerm t
  let : Field E := (fourierGenericGeometricGerm_isField t generic).toField
  have : IsSepClosed E := fourierGenericGeometricGerm_isSepClosed t generic
  let g : Spec (.of E) ⟶ Spec (.of A) := (chartOverCone t).pt.hom
  let φ : K →+* E := (Spec.preimage (g ≫ b)).hom
  have : NeZero (2 : E) := ⟨fun h ↦ NeZero.ne (2 : K) (φ.injective (by simpa only [map_ofNat,map_zero] using h))⟩
  exact (fourierFiniteModel_geometricFibreBinaryBound g p a).finite (pullbackSymmetry g (r)).hom

end DimensionGrowth
