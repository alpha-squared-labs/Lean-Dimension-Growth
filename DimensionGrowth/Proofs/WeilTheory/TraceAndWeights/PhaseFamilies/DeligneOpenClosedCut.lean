/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleCurveSelector

/-! Open and closed cuts with a specified presentation, acting on the
étale coefficient category by extension by zero and closed restriction. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
namespace DimensionGrowth.Deligne
open EtaleCompactSections
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

inductive OpenClosedCut (X : Scheme.{0}) where
  | retain | discard
  | branch (O : X.Opens) (inside outside : OpenClosedCut X)

namespace OpenClosedCut
variable {X Y : Scheme.{0}} (R : Type) [CommRing R]
local notation "Sh(" S ")" => Sheaf (Scheme.smallEtaleTopology S) (ModuleCat R)

def select (T : OpenClosedCut X) (A B : Sh(X) ⥤ Sh(X)) : Sh(X) ⥤ Sh(X) :=
  match T with
  | .retain => A
  | .discard => B
  | .branch O l r => constructibleOpenFunctor O (l.select A B) (r.select A B)

instance select_additive (T : OpenClosedCut X) (A B : Sh(X) ⥤ Sh(X)) [A.Additive] [B.Additive] :
    (T.select R A B).Additive := by
  induction T with
  | retain => exact inferInstanceAs A.Additive
  | discard => exact inferInstanceAs B.Additive
  | branch O l r hl hr => exact inferInstanceAs (constructibleOpenFunctor O (l.select R A B) (r.select R A B)).Additive

def pull (f : Y ⟶ X) : OpenClosedCut X → OpenClosedCut Y
  | .retain => .retain
  | .discard => .discard
  | .branch O a b => .branch (f ⁻¹ᵁ O) (pull f a) (pull f b)

def support : OpenClosedCut X → Set X
  | .retain => Set.univ
  | .discard => ∅
  | .branch O a b => (O ∩ a.support) ∪ ((O : Set X)ᶜ ∩ b.support)

def opens : OpenClosedCut X → Finset X.Opens
  | .retain | .discard => ∅
  | .branch O a b => insert O (a.opens ∪ b.opens)

theorem support_pull (f : Y ⟶ X) (T : OpenClosedCut X) :
    (T.pull f).support = f ⁻¹' T.support := by
  induction T with
  | retain => rfl
  | discard => rfl
  | branch O l r hl hr =>
    simp only [pull,support,hl,hr,Set.preimage_union,Set.preimage_inter,Set.preimage_compl]
    rfl

theorem opens_pull (f : Y ⟶ X) (T : OpenClosedCut X) :
    (T.pull f).opens = T.opens.image (fun O ↦ f ⁻¹ᵁ O) := by
  induction T with
  | retain | discard => simp [pull,opens]
  | branch O l r hl hr => simp only [pull,opens,hl,hr,Finset.image_insert,Finset.image_union]

/-- The same tests work on arbitrary test schemes and for any two input
functors. On a region of constant tests the output is the selected input. -/
theorem select_region (T : OpenClosedCut X) (A B : Sh(X) ⥤ Sh(X)) (g : Y ⟶ X)
    (tests : ∀ O ∈ T.opens, (∀ y, g y ∈ O) ∨ (∀ y, g y ∉ O)) :
    ((∀ y, g y ∈ T.support) ∧ ∀ F, Nonempty ((arithmeticPullback g (ModuleCat.{0} R)).obj ((T.select R A B).obj F) ≅
      (arithmeticPullback g (ModuleCat.{0} R)).obj (A.obj F))) ∨
    ((∀ y, g y ∉ T.support) ∧ ∀ F, Nonempty ((arithmeticPullback g (ModuleCat.{0} R)).obj ((T.select R A B).obj F) ≅
      (arithmeticPullback g (ModuleCat.{0} R)).obj (B.obj F))) := by
  induction T with
  | retain => exact .inl ⟨fun _ ↦ Set.mem_univ _,fun _ ↦ ⟨Iso.refl _⟩⟩
  | discard => exact .inr ⟨fun _ ↦ Set.notMem_empty _,fun _ ↦ ⟨Iso.refl _⟩⟩
  | branch O l r hl hr =>
    rcases tests O (Finset.mem_insert_self ..) with yes | no
    · have eq (F) := constructibleOpenChoice_pullbackInside O ((l.select R A B).obj F) ((r.select R A B).obj F) g yes
      rcases hl (fun U h ↦ tests U (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))) with a | b
      · exact .inl ⟨fun y ↦ .inl ⟨yes y,a.1 y⟩,fun F ↦ ⟨eq F ≪≫ (a.2 F).some⟩⟩
      · exact .inr ⟨fun y h ↦ h.elim (fun v ↦ b.1 y v.2) (fun v ↦ v.1 (yes y)),fun F ↦ ⟨eq F ≪≫ (b.2 F).some⟩⟩
    · have eq (F) := constructibleOpenChoice_pullbackOutside O ((l.select R A B).obj F) ((r.select R A B).obj F) g no
      rcases hr (fun U h ↦ tests U (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))) with a | b
      · exact .inl ⟨fun y ↦ .inr ⟨no y,a.1 y⟩,fun F ↦ ⟨eq F ≪≫ (a.2 F).some⟩⟩
      · exact .inr ⟨fun y h ↦ h.elim (fun v ↦ no y v.1) (fun v ↦ b.1 y v.2),fun F ↦ ⟨eq F ≪≫ (b.2 F).some⟩⟩

end OpenClosedCut
end DimensionGrowth.Deligne
