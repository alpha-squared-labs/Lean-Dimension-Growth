/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-! Closed geometric points detect étale sheaves on a Jacobson base. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.RatioLeray
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An étale covering condition on a Jacobson scheme can be tested using
geometric points above the closed points. Every object of the small site
is again Jacobson and its closed points have closed images in the base. -/
theorem conservative_of_closedPoints {Y : Scheme.{0}} [JacobsonSpace Y]
    {ι : Type*} {Ω : ι → Type} [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
    (s : ∀ i, Spec (.of (Ω i)) ⟶ Y)
    (cover : ∀ y ∈ closedPoints Y, ∃ i, s i default = y) :
    (ObjectProperty.ofObj (fun i ↦ Scheme.pointSmallEtale (s i))).IsConservativeFamilyOfPoints :=
  .mk' (fun X R hR ↦ by
    obtain ⟨α, T, f, rfl⟩ := R.exists_eq_ofArrows
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    let U : Set X.left := ⋃ a, Set.range (f a).left
    have op : IsOpen U := isOpen_iUnion (fun a ↦ (f a).left.isOpenMap.isOpen_range)
    have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace (Y:=Y) X.hom
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    obtain ⟨t, ht, closed⟩ := nonempty_inter_closedPoints (Z:=Uᶜ) ⟨x,hx⟩ op.isClosed_compl.isLocallyClosed
    apply ht
    simp only [U,Set.mem_iUnion,Set.mem_range]
    obtain ⟨i,hi⟩ := cover (X.hom t) (Scheme.Hom.closedPoints_subset_preimage_closedPoints (Y:=Y) X.hom closed)
    obtain ⟨t',ht'⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective (s i) hi X ⟨t,by simp⟩
    rw [Subtype.ext_iff] at ht'
    simp only [Functor.id_obj,Scheme.pointSmallEtaleFiberObjToPreimage_coe,Scheme.Etale.forget_obj_left] at ht'
    subst ht'
    obtain ⟨W,g,⟨Z,p,_,⟨a⟩,rfl⟩,y,rfl⟩ := hR ⟨_,⟨i⟩⟩ t'
    exact ⟨a,(Scheme.pointSmallEtaleFiberObjToPreimage (s i) hi (y ≫ p.hom)).val,rfl⟩)

/-- On a locally finite type scheme over an algebraically closed field the
rational points suffice to detect sheaves on the entire small étale site. -/
theorem conservative_of_algebraicallyClosedRationalPoints {K : Type} [Field K] [IsAlgClosed K]
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] :
    (ObjectProperty.ofObj (fun s : {s : Spec (.of K) ⟶ Y // s ≫ f = 𝟙 _} ↦
      Scheme.pointSmallEtale s.val)).IsConservativeFamilyOfPoints := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace f
  apply conservative_of_closedPoints
  intro y hy
  exact ⟨⟨pointOfClosedPoint f y hy,pointOfClosedPoint_comp ..⟩,pointOfClosedPoint_apply ..⟩

/-- The same fixed algebraically closed extension supplies the detecting
points on the original arithmetic scheme, before any base change. -/
theorem conservative_of_fieldExtensionPoints {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    (ObjectProperty.ofObj (fun s : {s : Spec (.of Ω) ⟶ Y // s ≫ f = Spec.algebraMap k Ω} ↦
      Scheme.pointSmallEtale s.val)).IsConservativeFamilyOfPoints := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace f
  let a := Spec.algebraMap k Ω
  let u := pullback.fst f a
  let v := pullback.snd f a
  have sa : Surjective a := ⟨fun _ ↦ ⟨default,Subsingleton.elim ..⟩⟩
  have su : Surjective u := inferInstanceAs (Surjective (pullback.fst f a))
  have : LocallyOfFiniteType v := inferInstanceAs (LocallyOfFiniteType (pullback.snd f a))
  have : JacobsonSpace (pullback f a : Scheme.{0}) := LocallyOfFiniteType.jacobsonSpace v
  apply conservative_of_closedPoints
  intro y closed
  obtain ⟨t,ht⟩ := u.surjective y
  have nonempty : (u ⁻¹' {y}).Nonempty := ⟨t,ht⟩
  obtain ⟨z,hz,hc⟩ := nonempty_inter_closedPoints nonempty ((show IsClosed {y} from closed).preimage u.continuous).isLocallyClosed
  let b := pointOfClosedPoint v z hc
  refine ⟨⟨b ≫ u,?_⟩,?_⟩
  · change (b ≫ pullback.fst f a) ≫ f = a
    rw [Category.assoc,pullback.condition,←Category.assoc,show b ≫ v = 𝟙 _ from pointOfClosedPoint_comp ..,Category.id_comp]
  · change u (pointOfClosedPoint v z hc default) = y
    exact (congrArg u (pointOfClosedPoint_apply v z hc default)).trans hz

end DimensionGrowth.RatioLeray
