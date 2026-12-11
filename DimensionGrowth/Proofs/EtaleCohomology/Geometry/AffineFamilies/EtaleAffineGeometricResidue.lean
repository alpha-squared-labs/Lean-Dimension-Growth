/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricGermHensel
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! At a geometric point valued in a separable closure of the residue
field, evaluation identifies the residue field of the small étale stalk
with that very separable closure. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] geometricGerm_henselian geometricGerm_residue_isSepClosed

variable {A : Type} [CommRing A] (p : Ideal A) [p.IsPrime]
local notation "κ" => p.ResidueField
local notation "Ω" => SeparableClosure κ

/-- The geometric point of affine space specified by a prime and its
separable residue closure. -/
def affineResidueGeometricPoint : Spec (.of Ω) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom ((algebraMap κ Ω).comp (algebraMap A κ)))

theorem affineResidueGeometricPoint_image :
    affineResidueGeometricPoint p default = (⟨p,inferInstance⟩ : PrimeSpectrum A) := by
  let z : Spec (.of Ω) := default
  apply PrimeSpectrum.ext
  ext a
  change algebraMap κ Ω (algebraMap A κ a) ∈ z.asIdeal ↔ a ∈ p
  rw [z.asIdeal.eq_bot_of_prime,Ideal.mem_bot,map_eq_zero]
  exact Ideal.algebraMap_residueField_eq_zero

local notation "s" => affineResidueGeometricPoint p
local notation "G" => etaleCartierRingGerm (s)

/-- The affine coordinate map to the stalk. -/
def affineCoordinateGerm : A →+* G :=
  (baseEtaleRingHom (s)).comp (Scheme.ΓSpecIso (.of A)).inv.hom

theorem affineCoordinateGerm_evaluation (a : A) :
    geometricGermEvaluation (s) (affineCoordinateGerm p a) = algebraMap κ Ω (algebraMap A κ a) := by
  let f := (algebraMap κ Ω).comp (algebraMap A κ)
  change (Scheme.ΓSpecIso (.of Ω)).hom (etaleRingGermEvaluation (s)
    (baseEtaleRingHom (s) ((Scheme.ΓSpecIso (.of A)).inv a))) = f a
  rw [baseEtaleRingHom_evaluation]
  change ((Scheme.ΓSpecIso (.of A)).inv ≫ (Spec.map (CommRingCat.ofHom f)).appTop ≫
    (Scheme.ΓSpecIso (.of Ω)).hom) a = _
  rw [← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

/-- Evaluation onto the chosen geometric field. The copy of κ in the
stalk residue field is obtained by localizing A/p. -/
theorem affineGeometricResidue_surjective : Function.Surjective (geometricGermResidueEmbedding (s)) := by
  let D := ResidueField G
  let j : D →+* Ω := geometricGermResidueEmbedding (s)
  let h : A →+* D := (residue G).comp (affineCoordinateGerm p)
  have value (a : A) : j (h a) = algebraMap κ Ω (algebraMap A κ a) := affineCoordinateGerm_evaluation p a
  have ker (a : A) : h a = 0 ↔ a ∈ p := by
    rw [← (map_eq_zero j (a := h a)),value,map_eq_zero,Ideal.algebraMap_residueField_eq_zero]
  let h' := Ideal.Quotient.lift p h (fun a ha ↦ (ker a).mpr ha)
  have inj : Function.Injective h' := (injective_iff_map_eq_zero h').mpr (by
    intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact fun ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ((ker a).mp ha))
  let i : κ →+* D := IsFractionRing.lift inj
  have tower : j.comp i = algebraMap κ Ω := by
    apply IsFractionRing.ringHom_ext (A := A ⧸ p)
    intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    change j (IsFractionRing.lift inj (algebraMap (A ⧸ p) κ (Ideal.Quotient.mk p a))) = _
    rw [IsFractionRing.lift_algebraMap]
    exact value a
  let := i.toAlgebra
  let := j.toAlgebra
  have : IsScalarTower κ D Ω := IsScalarTower.of_algebraMap_eq' tower.symm
  have : Algebra.IsSeparable D Ω := Algebra.isSeparable_tower_top_of_isSeparable κ D Ω
  exact IsSepClosed.algebraMap_surjective D Ω

/-- Canonical residue isomorphism, induced by evaluating actual germs. -/
def affineGeometricResidueEquiv : ResidueField G ≃+* Ω :=
  RingEquiv.ofBijective (geometricGermResidueEmbedding (s))
    ⟨RingHom.injective _,affineGeometricResidue_surjective p⟩

end DimensionGrowth.EtaleCompactSections
