/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericCoordinateExcision

/-! Closed-set induction on the source, with arbitrary scheme structures
on each closed subscheme and genuine open-closed complements. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Topology TopologicalSpace
namespace DimensionGrowth.Deligne
set_option autoImplicit false

/-- Every nonempty Noetherian scheme has an irreducible affine open,
including nonreduced schemes and schemes with intersecting components. -/
theorem exists_irreducibleAffineSourceOpen (Y : Scheme.{0}) [IsNoetherian Y] [Nonempty Y] :
    ∃ U : Y.Opens, IsAffineOpen U ∧ (U : Set Y).Nonempty ∧ IrreducibleSpace U.toScheme := by
  let x := Classical.choice ‹Nonempty Y›
  obtain ⟨o,opened,⟨y,hy⟩,sub⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _
    (irreducibleComponent_mem_irreducibleComponents x)
  let V : Y.Opens := ⟨o,opened⟩
  obtain ⟨U,aff,yU,UV⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ V from hy)
  have hU := isIrreducible_irreducibleComponent (x:=x) |>.2.open_subset U.isOpen (UV.trans sub)
  exact ⟨U,aff,⟨y,yU⟩,isIrreducible_iff_irreducibleSpace.mp ⟨⟨y,yU⟩,hU⟩⟩

/-- A property of immersed source charts follows on the original scheme
if it holds on an open in each nonempty closed subscheme and satisfies
open-closed excision. The closed complement has its reduced structure. -/
theorem noetherianSource_openClosedInduction {X : Scheme.{0}} [IsNoetherian X]
    (P : ∀ {Y : Scheme.{0}}, (Y ⟶ X) → Prop)
    (zero : ∀ {Y : Scheme.{0}} (a : Y ⟶ X) [IsClosedImmersion a] [IsNoetherian Y] [IsEmpty Y], P a)
    (piece : ∀ {Y : Scheme.{0}} (a : Y ⟶ X) [IsClosedImmersion a] [IsNoetherian Y] [Nonempty Y],
      ∃ U : Y.Opens, (U : Set Y).Nonempty ∧ P (U.ι ≫ a))
    (glue : ∀ {Y Z : Scheme.{0}} (a : Y ⟶ X) [IsClosedImmersion a] [IsNoetherian Y]
      (U : Y.Opens) (c : Z ⟶ Y) [IsClosedImmersion c] [IsNoetherian Z],
      Set.range U.ι.base=(Set.range c.base)ᶜ → P (U.ι ≫ a) → P (c ≫ a) → P a) : P (𝟙 X) := by
  classical
  have induction (H : Closeds X) : ∀ {Y : Scheme.{0}} (a : Y ⟶ X) [IsClosedImmersion a] [IsNoetherian Y],
      Set.range a.base=(H : Set X) → P a := by
    apply (wellFounded_lt (α:=Closeds X)).induction H
    clear H
    intro H ih Y a ca ny range
    have : IsLocallyNoetherian Y := @IsNoetherian.toIsLocallyNoetherian Y ny
    cases isEmpty_or_nonempty Y with
    | inl empty => exact zero a
    | inr ne =>
      obtain ⟨U,⟨x,mem⟩,test⟩ := piece a
      let I := Scheme.IdealSheafData.vanishingIdeal (⟨(U : Set Y)ᶜ,U.isOpen.isClosed_compl⟩ : Closeds Y)
      let c := I.subschemeι
      have : IsClosedImmersion c := inferInstanceAs (IsClosedImmersion I.subschemeι)
      have : LocallyOfFiniteType c := (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType c).mp inferInstance |>.2
      have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian c
      have : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace c
      have : IsNoetherian I.subscheme := ⟨⟩
      have eq : Set.range c.base=(U : Set Y)ᶜ := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
      let H' : Closeds X := ⟨Set.range (c ≫ a).base,(c ≫ a).isClosedEmbedding.isClosed_range⟩
      have lt : H'<H := by
        apply lt_of_le_of_ne
        · rintro _ ⟨t,rfl⟩
          change (c ≫ a) t∈(H : Set X)
          rw [←range]; exact ⟨c t,rfl⟩
        · intro same
          have hit : a x∈(H' : Set X) := by rw [same,←range]; exact ⟨x,rfl⟩
          obtain ⟨t,ht⟩ := hit
          have cx : c t=x := a.isClosedEmbedding.injective ht
          have outside : c t∈(U : Set Y)ᶜ := by rw [←eq]; exact ⟨t,rfl⟩
          exact outside (cx ▸ mem)
      exact glue a U c (by rw [eq,compl_compl,U.range_ι]) test (ih H' lt (c ≫ a) rfl)
  exact induction ⊤ (𝟙 X) (Set.range_id)

end DimensionGrowth.Deligne
