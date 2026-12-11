/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomCoefficientStalk
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-! A coefficient transition of internal Hom sheaves is itself a base
change when both inputs are base changes and the source sheaves are
locally free of rank two. This includes nonflat coefficient quotients. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ChangeOfRings TensorProduct
namespace DimensionGrowth.EtaleLinearHom

section Module
variable {R L : Type} [CommRing R] [CommRing L] [Algebra R L]
local notation "h" => algebraMap R L
set_option quotPrecheck false in
local notation "D" => ModuleCat.restrictScalars.{0} (h)

local instance restrictTower (N : ModuleCat.{0} L) : IsScalarTower R L ↑((D).obj N) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Compare the categorical scalar extension of a module map with its tensor
product universal property at the original coefficient homomorphism. -/
theorem extendModuleMap_isIso_iff_baseChange {M : ModuleCat.{0} R} {N : ModuleCat.{0} L}
    (v : M ⟶ (D).obj N) : IsIso (extendModuleMap (h) v) ↔ IsBaseChange L v.hom := by
  let t := extendScalarsTensor R L M
  constructor
  · intro hv
    let e : L ⊗[R] M ≃ₗ[L] ↑((D).obj N) := t.symm.trans (asIso (extendModuleMap (h) v)).toLinearEquiv
    apply IsBaseChange.of_equiv e
    intro x
    have ht : t.symm ((1:L) ⊗ₜ[R] x) = (1:L) ⊗ₜ[R,h] x :=
      t.injective ((t.apply_symm_apply _).trans (extendScalarsTensor_tmul R L M 1 x).symm)
    exact (congrArg (fun y ↦ extendModuleMap (h) v y) ht).trans (extendModuleMap_one (h) v x)
  · intro hv
    let e : ↑((ModuleCat.extendScalars.{0,0,0} (h)).obj M) ≃ₗ[L] N := t.trans hv.equiv
    have eq : extendModuleMap (h) v = ModuleCat.ofHom e.toLinearMap := by
      apply ModuleCat.ExtendScalars.hom_ext
      intro x
      exact (extendModuleMap_one (h) v x).trans
        (((congrArg hv.equiv (extendScalarsTensor_tmul R L M 1 x)).trans
          ((hv.equiv_tmul 1 x).trans (one_smul L _))).symm)
    rw [eq]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective

end Module

variable {S : Scheme.{0}} {R L : Type} [CommRing R] [CommRing L]
  (h : R →+* L) {F G : ModSheaf S R} {F' G' : ModSheaf S L}
local notation "J" => S.smallEtaleTopology
set_option quotPrecheck false in
local notation "D" => ModuleCat.restrictScalars.{0} h

theorem semilinearStalkMap_baseChange {T : ModSheaf S R} {T' : ModSheaf S L}
    (c : T ⟶ (sheafCompose J D).obj T') [IsIso (extendSheafMap h c)]
    (Φ : GrothendieckTopology.Point.{0} J) :
    IsIso (extendModuleMap h (semilinearStalkMap h c Φ)) := by
  have : IsIso ((extendScalarsStalk h T Φ).hom ≫ extendModuleMap h (semilinearStalkMap h c Φ)) := by
    rw [extendSheafMap_stalk]
    infer_instance
  exact IsIso.of_isIso_comp_left (extendScalarsStalk h T Φ).hom _

theorem rankTwo_fibre_basis {T : ModSheaf S R} (Φ : GrothendieckTopology.Point.{0} J)
    (hT : T.IsLocallyConstantIn J HasRankTwo) :
    Nonempty (Module.Basis (Fin 2) R (fibre Φ T)) := by
  obtain ⟨u⟩ : Nonempty Φ.fiber.Elements := IsCofiltered.nonempty
  have cov := (T.isLocallyConstantIn_iff HasRankTwo).mp hT u.obj
  obtain ⟨U,f,hf,y,_⟩ := Φ.jointly_surjective _ cov u.val
  obtain ⟨M,⟨b⟩,⟨e⟩⟩ := (T.locallyConstantSieve_apply HasRankTwo f).mp hf
  exact ⟨b.map (frameGermIso T Φ y e).toLinearEquiv⟩

variable (a : F ⟶ (sheafCompose S.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)).obj F')
  (b : G ⟶ (sheafCompose S.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)).obj G')
  [IsIso (extendSheafMap h a)] [IsIso (extendSheafMap h b)]
  (hF : F.IsLocallyConstantIn S.smallEtaleTopology HasRankTwo)
  (hF' : F'.IsLocallyConstantIn S.smallEtaleTopology HasRankTwo)

include hF hF'

/-- On a stalk, use the finite free module base-change theorem for Hom.
The comparison of the two module maps follows by evaluating on the
images of the original vectors, which generate the new source. -/
theorem changeLinearHomSheaf_stalk_baseChange_isIso (Φ : GrothendieckTopology.Point.{0} J) :
    IsIso (extendModuleMap h (semilinearStalkMap h (changeLinearHomSheaf h a b) Φ)) := by
  let := h.toAlgebra
  let α := semilinearStalkMap h a Φ
  let β := semilinearStalkMap h b Φ
  let γ := semilinearStalkMap h (changeLinearHomSheaf h a b) Φ
  let P := (D).obj (fibre Φ F')
  let Q := (D).obj (fibre Φ G')
  let H := (D).obj (fibre Φ (linearHomSheaf F' G'))
  let : IsScalarTower R L P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : IsScalarTower R L Q := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : IsScalarTower R L H := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have A : IsBaseChange L α.hom := (extendModuleMap_isIso_iff_baseChange α).mp (semilinearStalkMap_baseChange h a Φ)
  have B : IsBaseChange L β.hom := (extendModuleMap_isIso_iff_baseChange β).mp (semilinearStalkMap_baseChange h b Φ)
  obtain ⟨basis⟩ := rankTwo_fibre_basis Φ hF
  let : Module.Free R (fibre Φ F) := Module.Free.of_basis basis
  let : Module.Finite R (fibre Φ F) := Module.Finite.of_basis basis
  let u := (fibreHomIso F G Φ hF).toLinearEquiv.trans (ModuleCat.homLinearEquiv (S := R))
  let u' : ↑H ≃ₗ[L] (P →ₗ[L] Q) :=
    (fibreHomIso F' G' Φ hF').toLinearEquiv.trans (ModuleCat.homLinearEquiv (S := L))
  let c := IsBaseChange.linearMapLeftRightHom A β.hom
  have hc : c.comp u.toLinearMap = (u'.restrictScalars R).toLinearMap.comp γ.hom := by
    apply LinearMap.ext
    intro z
    apply A.algHom_ext
    intro x
    exact (IsBaseChange.linearMapLeftRightHom_comp_apply A β.hom (u z) x).trans
      (changeLinearHomSheaf_stalk_eval Φ h a b z x).symm
  apply (extendModuleMap_isIso_iff_baseChange γ).2
  exact (IsBaseChange.iff_of_equiv_comm u u' hc).2 (IsBaseChange.linearMapLeftRight A B)

/-- Simultaneous coefficient extension for the actual internal Hom on the entire
small étale site. The target sheaves may have arbitrary rank. -/
theorem changeLinearHomSheaf_baseChange_isIso :
    IsIso (extendSheafMap h (changeLinearHomSheaf h a b)) := by
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).jointlyReflectIsomorphisms
    (ModuleCat.{0} L)).isIso_iff _).mpr
  rintro ⟨Φ,_⟩
  rw [← extendSheafMap_stalk h (changeLinearHomSheaf h a b) Φ]
  have := changeLinearHomSheaf_stalk_baseChange_isIso h a b hF hF' Φ
  infer_instance

end DimensionGrowth.EtaleLinearHom
