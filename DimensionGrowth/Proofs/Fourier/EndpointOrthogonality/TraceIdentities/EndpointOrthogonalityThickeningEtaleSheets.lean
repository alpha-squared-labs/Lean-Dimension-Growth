/-
The open-graph argument is adapted from the Tau Ceti contributors'
AlgebraicGeometry/Morphisms/Etale/UniversalHomeomorphism.lean.
Copyright (c) 2026 The Tau Ceti contributors. Apache 2.0.
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleArithmeticPullback
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-! Full faithfulness on the small étale site of a surjective closed immersion.
The open graph of a section cuts out the unique lift of that section, as in
the proof of topological invariance (Stacks Project, Tag 04DZ). -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem thickening_ext {A B V W : Scheme.{0}} (p : W ⟶ V) [Etale p]
    (i : A ⟶ B) [Surjective i] {a b : B ⟶ W} (base : a ≫ p = b ≫ p)
    (on : i ≫ a = i ≫ b) : a = b := by
  let d := pullback.diagonal p
  let u := pullback.lift a b base
  have fac : i ≫ u = (i ≫ a) ≫ d := by
    apply pullback.hom_ext
    · simp [u,d]
    · simpa [u,d] using on.symm
  have range : Set.range u ⊆ Set.range d := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := i.surjective x
    exact ⟨a (i z), congrArg (fun m : A ⟶ pullback p p ↦ m z) fac.symm⟩
  let l := IsOpenImmersion.lift d u range
  have hl : l ≫ d = u := IsOpenImmersion.lift_fac d u range
  have h₁ := congrArg (· ≫ pullback.fst p p) hl
  have h₂ := congrArg (· ≫ pullback.snd p p) hl
  simp only [Category.assoc,d,u,pullback.diagonal_fst,pullback.diagonal_snd,
    Category.comp_id,pullback.lift_fst,pullback.lift_snd] at h₁ h₂
  exact h₁.symm.trans h₂

private theorem thickening_injective_of_surjective {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [Surjective f] [UniversallyInjective (f ≫ g)] :
    UniversallyInjective g := by
  constructor
  intro X' Y' a b g' H
  have inj := UniversallyInjective.universally_injective _ _ _
    ((IsPullback.of_hasPullback a f).paste_horiz H)
  exact Function.Injective.of_comp_right (f := g'.base) inj (pullback.fst a f).surjective

private theorem thickening_section {A B W : Scheme.{0}} (i : A ⟶ B)
    [IsClosedImmersion i] [Surjective i] (p : W ⟶ B) [Etale p] (x : A ⟶ W)
    (hx : x ≫ p = i) : ∃ s : B ⟶ W, s ≫ p = 𝟙 B ∧ i ≫ s = x := by
  let q := pullback.fst p i
  let y := pullback.lift x (𝟙 A) (by simpa using hx)
  have hy : y ≫ pullback.snd p i = 𝟙 A := pullback.lift_snd ..
  have : IsSplitMono y := ⟨⟨⟨pullback.snd p i,hy⟩⟩⟩
  have : Etale (y ≫ pullback.snd p i) := hy ▸ inferInstanceAs (Etale (𝟙 A))
  have : Etale y := Etale.of_comp y (pullback.snd p i)
  have : IsOpenImmersion y := IsOpenImmersion.of_flat_of_mono y
  have yq : y ≫ q = x := pullback.lift_fst ..
  have hq : IsOpenMap q := q.isClosedEmbedding.isEmbedding.isInducing.isOpenMap
    (q.surjective.range_eq ▸ isOpen_univ)
  let O : W.Opens := ⟨Set.range x,by
    rw [← yq,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp]
    exact hq _ y.isOpenEmbedding.isOpen_range⟩
  let v := IsOpenImmersion.lift O.ι x (by simp [O])
  have hv : v ≫ O.ι = x := IsOpenImmersion.lift_fac ..
  have : Surjective v := by
    refine ⟨fun z ↦ ?_⟩
    have hz : O.ι z ∈ Set.range O.ι := ⟨z,rfl⟩
    rw [Scheme.Opens.range_ι] at hz
    obtain ⟨w,hw⟩ := hz
    exact ⟨w,O.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply,hv,hw])⟩
  have comp : v ≫ O.ι ≫ p = i := by rw [← Category.assoc,hv,hx]
  have : UniversallyInjective (v ≫ O.ι ≫ p) := comp ▸ inferInstanceAs (UniversallyInjective i)
  have : UniversallyInjective (O.ι ≫ p) := thickening_injective_of_surjective v _
  have : Surjective (v ≫ O.ι ≫ p) := comp ▸ inferInstanceAs (Surjective i)
  have : Surjective (O.ι ≫ p) := Surjective.of_comp v _
  have : Surjective (pullback.diagonal (O.ι ≫ p)) := (UniversallyInjective.iff_diagonal _).mp inferInstance
  have : IsIso (pullback.diagonal (O.ι ≫ p)) := (isIso_iff_isOpenImmersion_and_surjective _).mpr
    ⟨inferInstance,inferInstance⟩
  have : Mono (O.ι ≫ p) := (pullback.isIso_diagonal_iff _).mp inferInstance
  have : IsOpenImmersion (O.ι ≫ p) := IsOpenImmersion.of_flat_of_mono _
  have : IsIso (O.ι ≫ p) := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance,inferInstance⟩
  refine ⟨inv (O.ι ≫ p) ≫ O.ι,by simp,?_⟩
  rw [← hv, ← comp]
  simp

/-- Restriction to a surjective closed subscheme is fully faithful on étale schemes. -/
theorem thickeningEtale_map_bijective {X Y : Scheme.{0}} (i : X ⟶ Y)
    [IsClosedImmersion i] [Surjective i] (A B : Y.Etale) :
    Function.Bijective ((etaleBaseChange i).map : (A ⟶ B) → _) := by
  let F := etaleBaseChange i
  have : Etale B.hom := B.prop
  constructor
  · intro f g eq
    apply MorphismProperty.Over.Hom.ext
    apply thickening_ext B.hom (pullback.fst A.hom i) (f.w.trans g.w.symm)
    simpa using congrArg (fun m : F.obj A ⟶ F.obj B ↦ m.left ≫ pullback.fst B.hom i) eq
  · intro c
    let t := pullback.fst A.hom i
    let a := c.left ≫ pullback.fst B.hom i
    have w : a ≫ B.hom = t ≫ A.hom := by
      simp only [a,t,Category.assoc,pullback.condition]
      rw [← Category.assoc]
      exact congrArg (· ≫ i) c.w
    let x := pullback.lift a t w
    obtain ⟨s,hs,ht⟩ := thickening_section t (pullback.snd B.hom A.hom) x (pullback.lift_snd ..)
    let h : A ⟶ B := MorphismProperty.Over.homMk (s ≫ pullback.fst B.hom A.hom) (by
      rw [Category.assoc,pullback.condition,← Category.assoc,hs]
      exact Category.id_comp _)
    refine ⟨h,MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)⟩
    · change pullback.lift _ _ _ ≫ _ = a
      rw [pullback.lift_fst]
      change t ≫ s ≫ pullback.fst B.hom A.hom = a
      rw [← Category.assoc,ht,pullback.lift_fst]
    · exact (F.map h).w.trans c.w.symm

end DimensionGrowth.EndpointOrthogonality
