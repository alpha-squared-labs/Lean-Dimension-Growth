/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSmallCoefficientSystems
import Mathlib.Data.Quot

/-! Equality in a directed system of isomorphism classes with objectwise
comparisons for identity arrows and composable changes of stage. -/
@[expose] public noncomputable section
open CategoryTheory
namespace DimensionGrowth.Fourier
universe u v
variable {I : Type} (C : I → Type u) [∀ i, Category.{v} (C i)] [∀ i, Small.{0} (Skeleton (C i))]
    (R : I → I → Prop) (F : ∀ {i j}, R i j → C i ⥤ C j)

/-- The images of two representatives are isomorphic in one common stage. -/
def smallStageCommonIso {i j : I} (X : C i) (Y : C j) : Prop :=
  ∃ (s : I) (a : R i s) (b : R j s), Nonempty ((F a).obj X ≅ (F b).obj Y)

variable (idR : ∀ i, R i i) (compR : ∀ {i j s}, R i j → R j s → R i s)
    (upper : ∀ i j, ∃ t, R i t ∧ R j t)
    (one : ∀ {i} (X : C i), Nonempty ((F (idR i)).obj X ≅ X))
    (comp : ∀ {i j s} (a : R i j) (b : R j s) (X : C i), Nonempty ((F b).obj ((F a).obj X) ≅ (F (compR a b)).obj X))
local notation "P" => smallStageCommonIso C R F

include compR upper comp in
omit [∀ i, Small.{0} (Skeleton (C i))] in
private theorem smallStageCommonIso_trans {i j s : I} {X : C i} {Y : C j} {Z : C s}
    (e : (P) X Y) (f : (P) Y Z) : (P) X Z := by
  obtain ⟨v,xv,yv,⟨t⟩⟩ := e
  obtain ⟨w,yw,zw,⟨u⟩⟩ := f
  obtain ⟨a,va,wa⟩ := upper v w
  exact ⟨a,compR xv va,compR zw wa,⟨(comp xv va X).some.symm ≪≫ (F va).mapIso t ≪≫
    (comp yv va Y).some ≪≫ (comp yw wa Y).some.symm ≪≫ (F wa).mapIso u ≪≫ (comp zw wa Z).some⟩⟩

include idR compR upper one comp in
/-- A zigzag of changes between representatives can be witnessed over a single stage. -/
theorem smallStageClass_eq_iff_common {i j : I} (X : C i) (Y : C j) :
    smallStageClass C R F i X = smallStageClass C R F j Y ↔ (P) X Y := by
  constructor
  · intro h
    have zig {x y : SmallStageObject C} (eq : Quot.mk (smallStageExtension C R F) x = Quot.mk _ y) :
        (P) (smallStageObjectOut C x) (smallStageObjectOut C y) := by
      have path := Quot.eqvGen_exact eq
      clear eq
      induction path with
      | refl x => exact ⟨x.1,idR _,idR _,⟨Iso.refl _⟩⟩
      | rel x y e =>
        obtain ⟨a,⟨t⟩⟩ := e
        exact ⟨y.1,a,idR _,⟨t ≪≫ (one _).some.symm⟩⟩
      | symm x y _ ih =>
        obtain ⟨s,a,b,⟨t⟩⟩ := ih
        exact ⟨s,b,a,⟨t.symm⟩⟩
      | trans x y z _ _ p q => exact smallStageCommonIso_trans C R F compR upper comp p q
    obtain ⟨s,a,b,⟨t⟩⟩ := zig h
    exact ⟨s,a,b,⟨(F a).mapIso (smallStageObjectOutIso C i X).symm ≪≫ t ≪≫ (F b).mapIso (smallStageObjectOutIso C j Y)⟩⟩
  · rintro ⟨s,a,b,⟨t⟩⟩
    exact (smallStageClass_eq_of_extension C R F i s a X _ ⟨t⟩).trans
      (smallStageClass_eq_of_extension C R F j s b Y _ ⟨Iso.refl _⟩).symm

end DimensionGrowth.Fourier
