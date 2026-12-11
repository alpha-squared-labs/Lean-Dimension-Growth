/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneProductPermutationSheaf
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DelignePositivePermutationCoefficients
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-! Values on a product sheet put the coefficient in the first factor and
the basis vector of the second sheet in the second factor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open scoped TensorProduct Classical
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {S : Scheme.{0}} (U V : S.Etale) {R : Type} [CommRing R] (M : ModuleCat.{0} R)
local notation "Y" W:arg => shrinkYoneda.{0}.obj W
local notation "P" V:arg M:arg => (permutationValuePresheaf V).obj M
local notation "Q" => (freeSections R S).obj V
local notation "J" => S.smallEtaleTopology
local notation "sh" => presheafToSheaf (J) (ModuleCat.{0} R)

def productValuesAt (W : S.Etaleᵒᵖ) :
    (P (U ⨯ V) M).obj W ≅ (P U M).obj W ⊗ (Q).obj W :=
  let I := (Y U).obj W
  let K := (Y V).obj W
  let e := (productSheets U V W).trans (Equiv.prodComm I K)
  (((Finsupp.domLCongr (R := R) (M := M) e).trans (Finsupp.curryLinearEquiv R)).trans
    (TensorProduct.finsuppScalarRight R R (I →₀ M) K).symm).toModuleIso

theorem productValuesAt_single (W : S.Etaleᵒᵖ) (j : (Y (U ⨯ V)).obj W) (m : M) :
    (productValuesAt U V M W).hom (Finsupp.single j m) =
      Finsupp.single ((shrinkYoneda.{0}.map prod.fst).app W j) m ⊗ₜ[R]
        ModuleCat.freeMk ((shrinkYoneda.{0}.map prod.snd).app W j) := by
  let I := (Y U).obj W
  let K := (Y V).obj W
  let e := (productSheets U V W).trans (Equiv.prodComm I K)
  change (TensorProduct.finsuppScalarRight R R (I →₀ M) K).symm
    (Finsupp.curry ((Finsupp.domLCongr (R := R) (M := M) e) (Finsupp.single j m))) = _
  rw [Finsupp.domLCongr_single,Finsupp.curry_single,TensorProduct.finsuppScalarRight_symm_apply_single]
  rfl

set_option maxHeartbeats 1000000 in
private theorem productValuesAt_natural {W T : S.Etaleᵒᵖ} (g : W ⟶ T) :
    (P (U ⨯ V) M).map g ≫ (productValuesAt U V M T).hom =
      (productValuesAt U V M W).hom ≫ ((P U M).map g ⊗ₘ (Q).map g) := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro j m
  change (productValuesAt U V M T).hom (Finsupp.lmapDomain M R ((Y (U ⨯ V)).map g) (Finsupp.single j m)) =
    ((P U M).map g ⊗ₘ (Q).map g) ((productValuesAt U V M W).hom (Finsupp.single j m))
  rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,productValuesAt_single,productValuesAt_single,
    ModuleCat.MonoidalCategory.tensorHom_tmul]
  change _ = Finsupp.lmapDomain M R ((Y U).map g) (Finsupp.single _ m) ⊗ₜ[R]
    (ModuleCat.free R).map ((Y V).map g) (ModuleCat.freeMk _)
  rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,ModuleCat.free_map_apply]
  have f := (shrinkYoneda.{0}.map (prod.fst : U ⨯ V ⟶ U)).naturality_apply g j
  have t := (shrinkYoneda.{0}.map (prod.snd : U ⨯ V ⟶ V)).naturality_apply g j
  rw [f,t]

@[no_expose] def productValuesPresheaf : P (U ⨯ V) M ≅ (P U M) ⊗ (Q) :=
  NatIso.ofComponents (F := P (U ⨯ V) M) (G := (P U M) ⊗ (Q)) (productValuesAt U V M)
    (fun g ↦ productValuesAt_natural U V M g)

attribute [local instance] Sheaf.monoidalCategory

def productPermutationValueIso : (permutationValueSheaf (U ⨯ V)).obj M ≅
    (permutationValueSheaf U).obj M ⊗ coverPermutationSheaf R V :=
  (sh).mapIso (productValuesPresheaf U V M) ≪≫ (Functor.Monoidal.μIso (sh) (P U M) (Q)).symm

private theorem productValuesPresheaf_change {N : ModuleCat.{0} R} (u : M ⟶ N) :
    (permutationValuePresheaf (U ⨯ V)).map u ≫ (productValuesPresheaf U V N).hom =
      (productValuesPresheaf U V M).hom ≫ ((permutationValuePresheaf U).map u ⊗ₘ 𝟙 (Q)) := by
  apply NatTrans.ext
  funext W
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro j m
  change (productValuesAt U V N W).hom (Finsupp.mapRange u u.hom.map_zero (Finsupp.single j m)) =
    (((permutationValuePresheaf U).map u).app W ⊗ₘ 𝟙 ((Q).obj W))
      ((productValuesAt U V M W).hom (Finsupp.single j m))
  rw [Finsupp.mapRange_single,productValuesAt_single,productValuesAt_single,ModuleCat.MonoidalCategory.tensorHom_tmul]
  exact congrArg (fun z ↦ z ⊗ₜ[R] _) (Finsupp.mapRange_single (f := (u : M → N)) (hf := u.hom.map_zero)).symm

local notation "permPre" V:arg a:arg => Functor.whiskerRight (shrinkYoneda.{0}.map (a : V ⟶ V)) (sheetsWithValues M)

private theorem productValuesPresheaf_deck (a : U ⟶ U) (b : V ⟶ V) :
    (permPre (U ⨯ V) (prod.map a b)) ≫ (productValuesPresheaf U V M).hom =
      (productValuesPresheaf U V M).hom ≫ ((permPre U a) ⊗ₘ (freeSections R S).map b) := by
  apply NatTrans.ext
  funext W
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro j m
  change (productValuesAt U V M W).hom (Finsupp.lmapDomain M R ((shrinkYoneda.{0}.map (prod.map a b)).app W) (Finsupp.single j m)) =
    ((permPre U a).app W ⊗ₘ ((freeSections R S).map b).app W) ((productValuesAt U V M W).hom (Finsupp.single j m))
  rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,productValuesAt_single,productValuesAt_single,
    ModuleCat.MonoidalCategory.tensorHom_tmul]
  change _ = Finsupp.lmapDomain M R ((shrinkYoneda.{0}.map a).app W) (Finsupp.single _ m) ⊗ₜ[R]
    (ModuleCat.free R).map ((shrinkYoneda.{0}.map b).app W) (ModuleCat.freeMk _)
  rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,ModuleCat.free_map_apply]
  apply congrArg₂ (TensorProduct.tmul R)
  · apply congrArg (fun j ↦ Finsupp.single j m)
    apply shrinkYonedaObjObjEquiv.{0}.injective
    simp only [shrinkYonedaObjObjEquiv_map_app,Category.assoc,prod.map_fst]
  · apply congrArg (ModuleCat.freeMk (R := R))
    apply shrinkYonedaObjObjEquiv.{0}.injective
    simp only [shrinkYonedaObjObjEquiv_map_app,Category.assoc,prod.map_snd]

theorem productPermutationValueIso_change {N : ModuleCat.{0} R} (u : M ⟶ N) :
    (permutationValueSheaf (U ⨯ V)).map u ≫ (productPermutationValueIso U V N).hom =
      (productPermutationValueIso U V M).hom ≫ ((permutationValueSheaf U).map u ⊗ₘ 𝟙 (coverPermutationSheaf R V)) := by
  let h := (sh).congr_map (productValuesPresheaf_change U V M u)
  rw [Functor.map_comp,Functor.map_comp] at h
  change (sh).map _ ≫ (sh).map _ ≫ Functor.OplaxMonoidal.δ (sh) _ _ =
    ((sh).map _ ≫ Functor.OplaxMonoidal.δ (sh) _ _) ≫ _
  rw [← Category.assoc,h,Category.assoc,Category.assoc]
  have n := (Functor.OplaxMonoidal.δ_natural (sh) ((permutationValuePresheaf U).map u) (𝟙 (Q))).symm
  rw [(sh).map_id (Q)] at n
  exact congrArg ((sh).map (productValuesPresheaf U V M).hom ≫ ·) n

theorem productPermutationValueIso_deck (a : U ⟶ U) (b : V ⟶ V) :
    (permutationValueDeck (U ⨯ V) (prod.map a b)).app M ≫ (productPermutationValueIso U V M).hom =
      (productPermutationValueIso U V M).hom ≫ ((permutationValueDeck U a).app M ⊗ₘ
        ((freeSections R S ⋙ (sh)).map b)) := by
  let h := (sh).congr_map (productValuesPresheaf_deck U V M a b)
  rw [Functor.map_comp,Functor.map_comp] at h
  change (sh).map _ ≫ (sh).map _ ≫ Functor.OplaxMonoidal.δ (sh) _ _ =
    ((sh).map _ ≫ Functor.OplaxMonoidal.δ (sh) _ _) ≫ _
  rw [← Category.assoc,h,Category.assoc,Category.assoc]
  exact congrArg ((sh).map (productValuesPresheaf U V M).hom ≫ ·)
    (Functor.OplaxMonoidal.δ_natural (sh) (permPre U a) ((freeSections R S).map b)).symm

end DimensionGrowth.Deligne
