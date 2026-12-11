/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.EtaleCurveKummer
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteLocallyConstant
import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
public import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleDenseSubsite
public import StacksFrontier.CategoryTheory.Sites.Representable.SheafifiedYonedaSubcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-! Transport of the finite étale representatives in Stacks 03RV to the
original small étale site and the original coefficient universe. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{0}) (T : X.Etale)
local notation "V" => (Scheme.Etale.forget X).obj T
local notation "Y" => (Scheme.Etale.forget X).op ⋙ yoneda.obj (V)

/-- The presheaf of lifts to an étale scheme on the original small site is
a sheaf by subcanonicity of the slice of the big étale site. -/
theorem etaleTestRepresentable_isSheaf : Presheaf.IsSheaf X.smallEtaleTopology (Y) := by
  let J := Scheme.fpqcTopology.over X
  let H := Scheme.Etale.forget X
  have : H.IsContinuous X.smallEtaleTopology J := EtaleCompactSections.smallEtaleUnitsContinuous X
  apply H.op_comp_isSheaf_of_isSheaf _ J
  rw [isSheaf_iff_isSheaf_of_type]
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

variable (B : BigEtaleSite.{0}) (h : B.Contains X)
local notation "G" => SmallEtale.toEtaleSite B X h
local notation "J" => SmallEtale.topology B X h

/-- Subcanonicity on the bounded site follows by fully faithful restriction
of the geometric representing sheaf along the dense inclusion. -/
theorem boundedEtaleSubcanonical : (J).Subcanonical := by
  apply GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj
  intro A
  rw [← isSheaf_iff_isSheaf_of_type]
  let H := (G) ⋙ Scheme.Etale.forget X
  let ff := Functor.FullyFaithful.ofFullyFaithful H
  let e : yoneda.obj A ≅ (G).op ⋙ (Scheme.Etale.forget X).op ⋙ yoneda.obj (H.obj A) :=
    NatIso.ofComponents (fun _ ↦ ff.homEquiv.toIso) fun _ ↦ by
      ext x
      exact H.map_comp _ _
  exact (Presheaf.isSheaf_of_iso_iff e).mpr ((G).op_comp_isSheaf_of_isSheaf _ X.smallEtaleTopology _
    (etaleTestRepresentable_isSheaf X ((G).obj A)))

attribute [local instance] boundedEtaleSubcanonical

/-- Restriction and universe lifting send the geometric representing object
of the original site to the sheafified Yoneda object used in Stacks 03RV. -/
def boundedRepresentableIso (A : SmallEtale B X h) :
    (G).op ⋙ (((Scheme.Etale.forget X).op ⋙ yoneda.obj ((Scheme.Etale.forget X).obj ((G).obj A))) ⋙
      uliftFunctor.{1,0}) ≅ ((Sheaf.sheafifiedYoneda (J)).obj A).obj := by
  let H := (G) ⋙ Scheme.Etale.forget X
  let f := Functor.FullyFaithful.ofFullyFaithful H
  let e : (G).op ⋙ (((Scheme.Etale.forget X).op ⋙ yoneda.obj ((Scheme.Etale.forget X).obj ((G).obj A))) ⋙
      uliftFunctor.{1,0}) ≅ uliftYoneda.{1}.obj A := NatIso.ofComponents
    (fun i ↦ (Equiv.ulift.trans (f.homEquiv.symm.trans Equiv.ulift.symm)).toIso) (by
      intro i k φ
      ext x
      apply ULift.ext
      change f.preimage (H.map φ.unop ≫ x.down) = φ.unop ≫ f.preimage x.down
      apply f.map_injective
      rw [Functor.map_comp, f.map_preimage, f.map_preimage])
  exact e ≪≫ (sheafToPresheaf (J) _).mapIso ((Sheaf.uliftYonedaIsoSheafifiedYoneda (J)).app A)

variable {R : Type} [CommRing R] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))

/-- The exact sheaf on the bounded site to which Stacks 03RV applies. -/
def boundedCoefficientSets : Sheaf (J) (Type 1) :=
  ((G).sheafPushforwardContinuous (Type 1) (J) X.smallEtaleTopology).obj
    ((sheafCompose X.smallEtaleTopology (forget (ModuleCat R) ⋙ uliftFunctor.{1,0})).obj F)

/-- A sheafified Yoneda representative supplied by Stacks 03RV descends
through the full, faithful restriction to the original coefficient sheaf. -/
def originalCoefficientRepresentation (A : SmallEtale B X h)
    (rep : boundedCoefficientSets X B h F ≅ (Sheaf.sheafifiedYoneda (J)).obj A) :
    F.obj ⋙ forget _ ≅ (Scheme.Etale.forget X).op ⋙ yoneda.obj ((Scheme.Etale.forget X).obj ((G).obj A)) := by
  let T := (G).obj A
  let Z : Sheaf X.smallEtaleTopology Type := ⟨_, etaleTestRepresentable_isSheaf X T⟩
  let F₀ := (sheafCompose X.smallEtaleTopology (forget (ModuleCat R))).obj F
  let H := (SmallEtale.sheafEquiv B X h Type).inverse
  let lift := CategoryTheory.fullyFaithfulULiftFunctor.{1,0}.whiskeringRight ((SmallEtale B X h)ᵒᵖ)
  let e := (sheafToPresheaf (J) _).mapIso rep ≪≫ (boundedRepresentableIso X B h A).symm
  let b : (H.obj F₀).obj ≅ (H.obj Z).obj := lift.preimageIso e
  exact (sheafToPresheaf X.smallEtaleTopology _).mapIso
    (H.preimageIso (ObjectProperty.isoMk _ b : H.obj F₀ ≅ H.obj Z))

/-- The representatives from the bounded-site conclusion of 03RV are finite
étale on the original site at every precision of the given coefficient tower. -/
theorem originalFiniteCoefficientRepresentatives {I : Type} [Category.{0} I]
    (D : I ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (bounded : ∀ n, ∃ A : SmallEtale B X h, IsFinite (B.inclusion.map A.obj.hom) ∧
      Nonempty (boundedCoefficientSets X B h (D.obj n) ≅ (Sheaf.sheafifiedYoneda (J)).obj A)) :
    ∀ n, ∃ T : X.Etale, IsFinite T.hom ∧ Nonempty ((D.obj n).obj ⋙ forget _ ≅
      (Scheme.Etale.forget X).op ⋙ yoneda.obj ((Scheme.Etale.forget X).obj T)) := by
  intro n
  obtain ⟨A,hfin,⟨rep⟩⟩ := bounded n
  exact ⟨(G).obj A, hfin, ⟨originalCoefficientRepresentation X B h (D.obj n) A rep⟩⟩

/-- Finite locally constant coefficient sets give actual finite étale representatives
at every level, on the original site and in the original universe (Stacks 03RV). -/
theorem originalFiniteRepresentatives_of_locallyConstant {I : Type} [Category.{0} I]
    (D : I ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (localConst : ∀ n, Stacks.ConstantSheaf.IsFiniteLocallyConstant X.smallEtaleTopology
      ((sheafCompose X.smallEtaleTopology (forget (ModuleCat R) ⋙ uliftFunctor.{1,0})).obj (D.obj n))) :
    ∀ n, ∃ T : X.Etale, IsFinite T.hom ∧ Nonempty ((D.obj n).obj ⋙ forget _ ≅
      (Scheme.Etale.forget X).op ⋙ yoneda.obj ((Scheme.Etale.forget X).obj T)) := by
  let B := BigEtaleSite.containing X
  have h := BigEtaleSite.contains_containing X
  apply originalFiniteCoefficientRepresentatives X B h D
  intro n
  exact boundedRepresentative_of_finiteLocallyConstant X B h _ (localConst n)

end DimensionGrowth.Deligne

