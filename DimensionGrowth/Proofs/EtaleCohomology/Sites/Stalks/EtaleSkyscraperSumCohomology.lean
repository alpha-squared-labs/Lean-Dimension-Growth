/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleSkyscraperFiniteSections

/-! The actual sheaf coproduct of closed geometric point skyscrapers
has vanishing H¹ on a quasi-compact quasi-separated scheme. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {ι Ω : Type} [Field Ω] [IsSepClosed Ω]
  (p : ι → (Spec (.of Ω) ⟶ X)) [∀ i, IsClosedImmersion (p i)] (A : ι → AddCommGrpCat.{0})
local notation "D" => fun i ↦ (Scheme.pointSmallEtale (p i)).skyscraperSheaf (A i)
local notation "F" => ∐ (D)
local notation "Ab" => AddCommGrpCat.{0}
local notation "J" => X.smallEtaleTopology

attribute [local instance] etaleAbelianCoproduct

/-- For a possibly infinite set of distinct closed geometric points,
every degree-one class with coefficients in the sheaf coproduct of
their skyscrapers vanishes. -/
theorem skyscraperSum_H1_subsingleton [CompactSpace X] [QuasiSeparatedSpace X]
    (distinct : Function.Injective fun i ↦ p i (default : Spec (.of Ω))) :
    Subsingleton (Sheaf.H.{0} (F) 1) := by
  classical
  apply H1_vanishes_of_finiteAffineSupport
  intro b V affine cover z y lift
  let d := Injective.ι (F)
  let I := Injective.under (F)
  let Q := cokernel d
  let q := cokernel.π d
  let W (i j : b) := Scheme.Etale.mk (pullback.fst (V i).hom (V j).hom ≫ (V i).hom)
  let l (i j : b) : W i j ⟶ V i := MorphismProperty.Over.homMk (pullback.fst _ _)
  let r (i j : b) : W i j ⟶ V j := MorphismProperty.Over.homMk (pullback.snd _ _) pullback.condition.symm
  let dif (i j : b) := I.obj.map (l i j).op (y i) - I.obj.map (r i j).op (y j)
  have pre (i j : b) : ∃ t : (F).obj.obj (op (W i j)), d.hom.app _ t = dif i j := by
    let S := ShortComplex.cokernelSequence d
    let Ev := sheafToPresheaf J Ab ⋙ (evaluation _ Ab).obj (op (W i j))
    have ex := (TauCeti.cokernelSequence_shortExact d).exact.map_of_mono_of_preservesKernel Ev
      (inferInstanceAs (Mono d)) inferInstance
    apply (ShortComplex.ab_exact_iff _).mp ex (dif i j)
    change q.hom.app _ (I.obj.map _ _ - I.obj.map _ _) = 0
    rw [map_sub, q.hom.naturality_apply, q.hom.naturality_apply, lift i, lift j,
      ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      eq_toBase (l i j ≫ _), eq_toBase (r i j ≫ _), sub_self]
  choose t ht using pre
  have compact (i j : b) : CompactSpace (W i j).left :=
    have : IsAffine (V i).left := affine i
    have : IsAffine (V j).left := affine j
    have : QuasiCompact (V i).hom :=
      @quasiCompact_of_compactSpace (V i).left X (V i).hom inferInstance inferInstance
    @QuasiCompact.compactSpace_of_compactSpace _ (V j).left (pullback.snd (V i).hom (V j).hom)
      inferInstance (inferInstanceAs (CompactSpace (V j).left))
  choose support hs using fun i j ↦ skyscraperSum_section_finiteSupport p A distinct (W i j) (t i j)
  let k := Finset.univ.biUnion fun i : b ↦ Finset.univ.biUnion fun j : b ↦ support i j
  have bound (i j : b) : support i j ⊆ k := fun h hh ↦
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hh⟩⟩
  let a := skyscraperSubsumInclusion p A k
  let re := skyscraperSubsumProjection p A k
  let π := cokernel.π (a ≫ d)
  have same (i j : b) : (cokernel (a ≫ d)).obj.map (l i j).op (π.hom.app _ (y i)) =
      (cokernel (a ≫ d)).obj.map (r i j).op (π.hom.app _ (y j)) := by
    rw [← π.hom.naturality_apply, ← π.hom.naturality_apply]
    apply sub_eq_zero.mp
    rw [← map_sub]
    change π.hom.app _ (dif i j) = 0
    rw [← ht i j]
    have inc : re ≫ a = skyscraperSumTruncate p A k := skyscraperSubsum_project_include p A k
    let u := t i j
    have fixed : (skyscraperSumTruncate p A k).hom.app _ u = u := by
      calc
        _ = (skyscraperSumTruncate p A k).hom.app _ ((skyscraperSumTruncate p A (support i j)).hom.app _ u) :=
          congrArg _ (hs i j).symm
        _ = (skyscraperSumTruncate p A (support i j)).hom.app _ u :=
          congrArg (fun m : F ⟶ F ↦ m.hom.app _ u) (skyscraperSumTruncate_comp p A (bound i j))
        _ = u := hs i j
    have val := (congrArg (fun m : F ⟶ F ↦ m.hom.app _ u) inc).trans fixed
    change π.hom.app _ (d.hom.app _ u) = 0
    rw [← val]
    exact congrArg (fun m : _ ⟶ cokernel (a ≫ d) ↦ m.hom.app _ (re.hom.app _ u)) (cokernel.condition (a ≫ d))
  refine ⟨_,a,inferInstance,finiteSkyscraperSum_positiveCohomology
    (fun i : k ↦ Scheme.pointSmallEtale (p i.val)) (fun i ↦ A i.val) 0,?_⟩
  intro i j T f g _
  let fg := pullback.lift f.left g.left ((MorphismProperty.Over.w f).trans (MorphismProperty.Over.w g).symm)
  let u : T ⟶ W i j := MorphismProperty.Over.homMk fg (by
    change fg ≫ pullback.fst _ _ ≫ (V i).hom = T.hom
    rw [← Category.assoc, pullback.lift_fst]
    exact MorphismProperty.Over.w f)
  have left : u ≫ l i j = f := by
    apply (Scheme.Etale.forget _ ⋙ Over.forget _).map_injective
    exact pullback.lift_fst ..
  have right : u ≫ r i j = g := by
    apply (Scheme.Etale.forget _ ⋙ Over.forget _).map_injective
    exact pullback.lift_snd ..
  change (cokernel (a ≫ d)).obj.map f.op _ = (cokernel (a ≫ d)).obj.map g.op _
  rw [← left, ← right, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, same]

/-- Transfer the vanishing along a prescribed identification, for
example the order map from the Cartier divisor sheaf of a smooth curve. -/
theorem H1_vanishes_of_skyscraperSumIso [CompactSpace X] [QuasiSeparatedSpace X]
    (distinct : Function.Injective fun i ↦ p i (default : Spec (.of Ω)))
    {G : Sheaf J Ab} (ord : G ≅ F) : Subsingleton (Sheaf.H.{0} G 1) := by
  let v := (Sheaf.functorH.{0} J 1).mapIso ord
  have : Subsingleton ↑((Sheaf.functorH.{0} J 1).obj (F)) := skyscraperSum_H1_subsingleton p A distinct
  exact ((ConcreteCategory.isIso_iff_bijective v.hom).mp inferInstance).injective.subsingleton

end DimensionGrowth.EtaleCompactSections
