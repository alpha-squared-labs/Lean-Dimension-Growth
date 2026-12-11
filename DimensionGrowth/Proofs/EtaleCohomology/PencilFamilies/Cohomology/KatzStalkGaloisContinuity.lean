/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleStalkFrobeniusPowers
import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGaloisCover
public import Mathlib.FieldTheory.KrullTopology
import Mathlib.Topology.Algebra.OpenSubgroup

/-! Continuity of the Galois action on the original finite-level stalks
over an affine parameter base. An affine étale chart has finitely many
generators, whose values lie in a finite subextension. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.AffineEtaleStalk
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A K Ω : Type} [CommRing A] [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] (f : A →+* K)
local notation "S" => Spec (.of A)
local notation "Φ" => geometricPoint (Ω := Ω) f

/-- A finite extension fixes a specified lift to any étale neighbourhood
of the geometric parameter. -/
theorem exists_fixingSubgroup_lift (U : (S).Etale) (x : (Φ).fiber.obj U) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧
      ∀ σ ∈ L.fixingSubgroup, (pointMap f σ).hom.app U x = x := by
  let q : Spec (.of Ω) ⟶ U.left := x.left
  obtain ⟨C,j,_,hj,_⟩ := Scheme.exists_affine_mem_range_and_range_subset (x := q default) (U := ⊤) (by simp)
  have range : Set.range q ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    rwa [Subsingleton.elim z default]
  let u := IsOpenImmersion.lift j q range
  have fac : u ≫ j = q := IsOpenImmersion.lift_fac j q range
  have : Etale U.hom := U.prop
  let a := (Spec.preimage (j ≫ U.hom)).hom
  let : Algebra A C := a.toAlgebra
  have he : Etale (Spec.map (CommRingCat.ofHom a)) :=
    (Spec.map_preimage (j ≫ U.hom)) ▸ (inferInstance : Etale (j ≫ U.hom))
  have : Algebra.Etale A C := (HasRingHomProperty.Spec_iff (P := @Etale)).mp he
  let b := (algebraMap K Ω).comp f
  let : Algebra A Ω := b.toAlgebra
  let h := (Spec.preimage u).hom
  have over : h.comp a = b := by
    have e : u ≫ (j ≫ U.hom) = Spec.map (CommRingCat.ofHom b) :=
      (Category.assoc ..).symm.trans ((congrArg (· ≫ U.hom) fac).trans (Over.w x))
    have v := congrArg (fun m ↦ (Spec.preimage m).hom) e
    rwa [Spec.preimage_comp, Spec.preimage_map] at v
  let φ : C →ₐ[A] Ω := { __ := h, commutes' := DFunLike.congr_fun over }
  obtain ⟨t,ht⟩ := Algebra.FiniteType.out (R := A) (A := C)
  let s : Set Ω := φ '' (t : Set C)
  have : Finite s := (t.finite_toSet.image φ).to_subtype
  let L := IntermediateField.adjoin K s
  refine ⟨L,IntermediateField.finiteDimensional_adjoin (fun z _ ↦ (Algebra.IsAlgebraic.isAlgebraic z).isIntegral),?_⟩
  intro σ hσ
  let τ : Ω →ₐ[A] Ω := { __ := σ.toRingEquiv.toRingHom, commutes' := fun z ↦ σ.commutes (f z) }
  have fixed : τ.comp φ = φ := AlgHom.ext_of_adjoin_eq_top ht fun z hz ↦
    (IntermediateField.mem_fixingSubgroup_iff L σ).mp hσ (φ z) (IntermediateField.subset_adjoin K s ⟨z,hz,rfl⟩)
  have hu : Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ u = u := by
    rw [← Spec.map_preimage u,← Spec.map_comp]
    exact congrArg (fun v : C →ₐ[A] Ω ↦ Spec.map (CommRingCat.ofHom v.toRingHom)) fixed
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ q = q
  rw [← fac,← Category.assoc,hu]

variable {R : Type} [Ring R]

/-- Each germ has an open stabilizer in the Krull topology of the
geometric coefficient field, for the given stalk action on the pencil. -/
theorem stalkAction_isOpen_stabilizer (T : Sheaf (Spec (CommRingCat.of A)).smallEtaleTopology (ModuleCat.{0} R))
    (y : ((geometricPoint (Ω := Ω) f).sheafFiber (A := ModuleCat.{0} R)).obj T) :
    IsOpen {σ : Gal(Ω/K) | stalkAction f T σ y = y} := by
  obtain ⟨U,x,z,h⟩ := (Φ).toPresheafFiber_jointly_surjective (P := (T).obj) y
  obtain ⟨L,_,fixes⟩ := exists_fixingSubgroup_lift f U x
  let H : Subgroup Gal(Ω/K) := {
    carrier := {g | stalkAction f T g y = y}
    one_mem' := by simp
    mul_mem' := fun {g k} hg hk ↦ by
      change stalkAction f T (g*k) y = y
      rw [map_mul,mul_apply_eq_comp,hk,hg]
    inv_mem' := fun {g} hg ↦ by
      change stalkAction f T g⁻¹ y = y
      rw [← hg,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
      exact hg.symm }
  apply Subgroup.isOpen_mono (H₁ := L.fixingSubgroup) (H₂ := H) _ (IntermediateField.fixingSubgroup_isOpen L)
  intro σ hσ
  change ((pointMap f σ).sheafFiber.app T) y = y
  rw [← h]
  change ((Φ).toPresheafFiber U x T.obj ≫ (pointMap f σ).presheafFiber.app T.obj) z = _
  rw [pointMap_germ,fixes σ hσ]

end DimensionGrowth.AffineEtaleStalk
