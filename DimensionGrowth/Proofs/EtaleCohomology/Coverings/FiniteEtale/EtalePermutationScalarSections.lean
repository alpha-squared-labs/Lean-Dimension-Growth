/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleComponentPermutationCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteCoverModuleTransfer

/-! On an integral étale covering object every section of a constant sheaf is constant.
For binary coefficients this characterizes the nonzero scalar augmentation. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{0}} {R : Type} [CommRing R] (N : ModuleCat.{0} R)
local notation "J" => S.smallEtaleTopology
local notation "L" => (constantSheaf (J) (ModuleCat.{0} R)).obj N
local notation "η" => toSheafify (J) ((Functor.const S.Etaleᵒᵖ).obj N)

/-- Literal constant sections commute with every restriction. -/
theorem constantSection_restrict {V T : S.Etale} (h : T ⟶ V) (v : N) :
    (L).obj.map h.op ((η).app (op V) v) = (η).app (op T) v := ((η).naturality_apply h.op v).symm

/-- The constant-section map is surjective on every irreducible étale test object.
Two nonempty étale pieces meet after fibre product, so their local constants agree. -/
theorem constantSection_surjective_of_irreducible (V : S.Etale) [IrreducibleSpace V.left] :
    Function.Surjective ((η).app (op V)) := by
  intro s
  let D := Presheaf.imageSieve (η) s
  have mem : D ∈ (J) V := Presheaf.imageSieve_mem (J) (η) s
  obtain ⟨x⟩ := (inferInstance : Nonempty V.left)
  obtain ⟨T,t,z,⟨r,hr⟩,_⟩ := (covering_iff D).mp mem x
  have : Nonempty T.left := ⟨z⟩
  refine ⟨r,(L).isSeparated V D mem _ _ ?_⟩
  rintro W w ⟨r',hr'⟩
  change (η).app (op T) r = (L).obj.map t.op s at hr
  change (η).app (op W) r' = (L).obj.map w.op s at hr'
  rw [constantSection_restrict,← hr']
  by_cases empty : ⊥ ∈ (J) W
  · exact (L).isSeparated _ ⊥ empty _ _ (fun _ _ h ↦ h.elim)
  have : Nonempty W.left := (bot_not_cover_iff W).mp empty
  have etT : Etale (t.left : T.left ⟶ V.left) := inferInstanceAs (Etale t.left)
  have etW : Etale (w.left : W.left ⟶ V.left) := inferInstanceAs (Etale w.left)
  let a := pullback.fst t.left w.left
  let b := pullback.snd t.left w.left
  let Z : S.Etale := Scheme.Etale.mk (a ≫ T.hom)
  let i : Z ⟶ T := MorphismProperty.Over.homMk a rfl
  let j : Z ⟶ W := MorphismProperty.Over.homMk b (by
    change b ≫ W.hom = a ≫ T.hom
    rw [← MorphismProperty.Over.w t,← MorphismProperty.Over.w w,← Category.assoc,← Category.assoc]
    exact (congrArg (· ≫ V.hom) pullback.condition).symm)
  have eq : i ≫ t = j ≫ w := MorphismProperty.Over.Hom.ext pullback.condition
  apply congrArg ((η).app (op W))
  apply Presheaf.injective_app_of_isLocallyInjective_const (J) (η)
    ((bot_not_cover_iff Z).mpr (nonempty_fiberProduct t.left w.left))
  rw [← constantSection_restrict (S := S) N i,hr,← constantSection_restrict (S := S) N j,hr',
    ← Functor.map_comp_apply,← Functor.map_comp_apply,← op_comp,← op_comp,eq]

open IntegralEtaleComponentFamily
/-- With binary coefficients, zero and the augmentation are the only global
scalar functionals on a permutation sheaf represented by an irreducible object. -/
theorem binaryPermutationFunctional_eq_zero_or_augmentation (V : S.Etale) [IrreducibleSpace V.left]
    (a : coverPermutationSheaf (ZMod 2) V ⟶ constantModTwoModule S) :
    a = 0 ∨ a = permutationAugmentation (ZMod 2) V := by
  let M := ModuleCat.of (ZMod 2) (ZMod 2)
  let E := coverPermutationForms V (constantModTwoModule S)
  obtain ⟨r,hr⟩ := constantSection_surjective_of_irreducible M V (E a)
  change ZMod 2 at r
  have h : r = 0 ∨ r = 1 := (by decide : ∀ (x : ZMod 2), x = 0 ∨ x = 1) r
  rcases h with e | e
  · left
    apply E.injective
    rw [← hr,e,map_zero]
    have zero := coverPermutationForms_comp V (𝟙 (coverPermutationSheaf (ZMod 2) V)) (0 :
      coverPermutationSheaf (ZMod 2) V ⟶ constantModTwoModule S)
    rw [Category.id_comp] at zero
    exact zero.symm
  · right
    apply E.injective
    exact hr.symm.trans ((congrArg _ e).trans (E.apply_symm_apply _).symm)

end DimensionGrowth.EtaleCompactSections
