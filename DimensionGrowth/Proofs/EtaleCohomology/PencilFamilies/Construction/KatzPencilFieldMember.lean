/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzIntrinsicPencilHilbert
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilFibreEuler
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzIntrinsicPencilHilbert
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence
import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic

/-! The polarized fibres of the intrinsic pencil in Katz, Lemma 9. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Ample Stacks.GradedSections Stacks.TensorPowers Stacks.SectionProduct
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Pullback of the section-ring power in its natural-number convention. -/
def pullbackNatPowerIso {V X : Scheme.{0}} (a : V ⟶ X) (A : X.Modules)
    [IsInvertibleModule X A] (d : ℕ) :
    (Scheme.Modules.pullback a).obj (natTensorPow A d) ≅ natTensorPow ((Scheme.Modules.pullback a).obj A) d := by
  have natPow {W : Scheme.{0}} (B : W.Modules) [IsInvertibleModule W B] (n : ℕ) :
      natTensorPow B n = tensorPowModule W B (n : ℤ) :=
    Stacks.SectionRingGeometric.natTensorPow_eq_tensorPow (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf W) B n
  rw [natPow, natPow]
  exact Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso a A _

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
local notation "π" => Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))
local notation "uₖ" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "aₖ" => pullback.fst f (uₖ)
local notation "bₖ" => pullback.snd f (uₖ)
local notation "p₁" => pullback.fst f (π)
variable (A : X.Modules) [IsInvertibleModule X A] (m : ℕ)
    (L : powSections A 1) (G : powSections A m) (H : Γ(natTensorPow A (1 + m), ⊤))

/-- Identify the equation bundle on the parameter graph with the degree-d
power of the original polarization over the extension field. -/
def pencilFieldEquationIso (d : ℕ) (t : K) :
    (Scheme.Modules.pullback (pencilFieldGraph f t)).obj ((Scheme.Modules.pullback (p₁)).obj (natTensorPow A d)) ≅
      natTensorPow ((Scheme.Modules.pullback (aₖ)).obj A) d :=
  (Scheme.Modules.pullbackComp (pencilFieldGraph f t) (p₁)).app _ ≪≫
    eqToIso (congrArg (fun a ↦ (Scheme.Modules.pullback a).obj (natTensorPow A d))
      (show pencilFieldGraph f t ≫ (p₁) = (aₖ) from pullback.lift_fst ..)) ≪≫ pullbackNatPowerIso (aₖ) A d

/-- A graph cutting out the parameter fibre restricts a closed subscheme to
the closed subscheme with the pulled-back ideal. Both projections are retained. -/
private theorem pencilFibre_of_comap {V X S T : Scheme.{0}} {g : V ⟶ X} {b : V ⟶ S}
    {q : X ⟶ T} {v : S ⟶ T} (sq : IsPullback g b q v)
    (I : X.IdealSheafData) (J : V.IdealSheafData) (h : I.comap g = J) :
    ∃ i : J.subscheme ⟶ I.subscheme,
      IsPullback i (J.subschemeι ≫ b) (I.subschemeι ≫ q) v ∧ i ≫ I.subschemeι = J.subschemeι ≫ g := by
  subst J
  let e := I.comapIso g
  let i := e.hom ≫ pullback.snd g I.subschemeι
  have hι : i ≫ I.subschemeι = (I.comap g).subschemeι ≫ g := by
    simp only [i, ← I.comapIso_hom_fst g, Category.assoc, pullback.condition, e]
  have cut : IsPullback (I.comap g).subschemeι i g I.subschemeι :=
    IsPullback.of_iso_pullback ⟨hι.symm⟩ e (I.comapIso_hom_fst g) rfl
  exact ⟨i, cut.flip.paste_vert sq, hι⟩

/-- Pull a section back and express it in a specified isomorphic line bundle. -/
def pencilPullbackSection {V Y : Scheme.{0}} (g : V ⟶ Y) (E : Y.Modules) (B : V.Modules)
    (e : (Scheme.Modules.pullback g).obj E ≅ B) (σ : Γ(E, ⊤)) : B.sections :=
  (Stacks.NonvanishingSpelling.sectionsEquiv V B).symm (e.hom.app ⊤ (pullbackGlobalSections g E σ))

private theorem pencilPullbackSection_ideal_of_eq {V Y : Scheme.{0}} (g : V ⟶ Y) (E : Y.Modules) (B : V.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property E]
    [AlgebraicGeometry.SheafOfModules.IsInvertible V.sheaf.obj V.ringCatSheaf.property B]
    (e : (Scheme.Modules.pullback g).obj E ≅ B) (σ : Γ(E, ⊤)) (s : B.sections)
    (hs : s = pencilPullbackSection g E B e σ) :
    (AlgebraicGeometry.zeroScheme Y E σ).comap g = AlgebraicGeometry.zeroScheme V B (s.eval (op ⊤)) := by
  subst s
  rw [← Stacks.Divisors.zeroScheme_pullback]
  exact AlgebraicGeometry.zeroScheme_eq_of_iso e ((Stacks.NonvanishingSpelling.sectionsEquiv V B).apply_symm_apply _).symm

/-- The section H−tLG on the base-changed ambient scheme in its own degree-d
line bundle, obtained by restricting the universal equation to the graph. -/
abbrev pencilFieldMember (t : K) : (natTensorPow ((Scheme.Modules.pullback (aₖ)).obj A) (1 + m)).sections :=
  let D := natTensorPow A (1 + m)
  let E := (Scheme.Modules.pullback (p₁)).obj D
  let σ := pencilProductSection f D H (globalSection X D (mul L G))
  let B := (Scheme.Modules.pullback (aₖ)).obj A
  let F := natTensorPow B (1 + m)
  pencilPullbackSection (pencilFieldGraph f t) E F (pencilFieldEquationIso f A (1 + m) t) σ

/-- On the parameter graph the pullback ideal is the ideal of the degree-d member
on the extended ambient scheme. -/
theorem pencilFieldMember_ideal (t : K) :
    let B := (Scheme.Modules.pullback (aₖ)).obj A
    let s := pencilFieldMember f A m L G H t
    let J := @AlgebraicGeometry.zeroScheme _ (natTensorPow B (1 + m)) (isInvertibleModule_natTensorPow B _) (s.eval (op ⊤))
    let I := intrinsicTotalIdeal f A m L G H
    I.comap (pencilFieldGraph f t) = J := by
  let D := natTensorPow A (1 + m)
  let g := pencilFieldGraph f t
  let E := (Scheme.Modules.pullback (p₁)).obj D
  let B := (Scheme.Modules.pullback (aₖ)).obj A
  let F := natTensorPow B (1 + m)
  have hD : IsInvertibleModule X D := isInvertibleModule_natTensorPow A _
  have hE : IsInvertibleModule _ E := inferInstanceAs (IsInvertibleModule _ ((Scheme.Modules.pullback (p₁)).obj D))
  have hF : IsInvertibleModule _ F := isInvertibleModule_natTensorPow B _
  let σ := pencilProductSection f D H (globalSection X D (mul L G))
  let e := pencilFieldEquationIso f A (1 + m) t
  exact @pencilPullbackSection_ideal_of_eq _ _ g E F hE hF e σ (pencilFieldMember f A m L G H t) rfl

/-- The zero scheme of the actual degree-d member is a cartesian model of
the fibre. Its inclusion commutes with the maps to the original ambient X. -/
theorem pencilFieldMember_cartesian (t : K) :
    let B := (Scheme.Modules.pullback (aₖ)).obj A
    let s := pencilFieldMember f A m L G H t
    let J := @AlgebraicGeometry.zeroScheme _ (natTensorPow B (1 + m)) (isInvertibleModule_natTensorPow B _) (s.eval (op ⊤))
    let I := intrinsicTotalIdeal f A m L G H
    ∃ i : J.subscheme ⟶ I.subscheme,
      IsPullback i (J.subschemeι ≫ (bₖ)) (intrinsicTotalProjection f A m L G H) (pencilFieldParameter (k := k) t) ∧
      i ≫ I.subschemeι ≫ (p₁) = J.subschemeι ≫ (aₖ) := by
  intro B s J I
  obtain ⟨i, sq, hi⟩ := pencilFibre_of_comap (pencilFieldGraph_cartesian f t) I J (pencilFieldMember_ideal f A m L G H t)
  exact ⟨i, sq, by rw [← Category.assoc, hi, Category.assoc, show pencilFieldGraph f t ≫ (p₁) = (aₖ) from pullback.lift_fst ..]⟩

private def pencilRestrictedPowerIso {X Y V W : Scheme.{0}} (i : V ⟶ Y) (p : Y ⟶ X)
    (a : V ⟶ W) (b : W ⟶ X) (h : i ≫ p = a ≫ b) (A : X.Modules) [IsInvertibleModule X A] (n : ℕ) :
    (Scheme.Modules.pullback i).obj (tensorPowModule Y ((Scheme.Modules.pullback p).obj A) n) ≅
      (Scheme.Modules.pullback a).obj (tensorPowModule W ((Scheme.Modules.pullback b).obj A) n) :=
  (Scheme.Modules.pullback i).mapIso
      (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso p A n).symm ≪≫
    (Scheme.Modules.pullbackComp i p).app _ ≪≫
    eqToIso (congrArg (fun m ↦ (Scheme.Modules.pullback m).obj (tensorPowModule X A n)) h) ≪≫
    ((Scheme.Modules.pullbackComp a b).app _).symm ≪≫
    (Scheme.Modules.pullback a).mapIso
      (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso b A n)

/-- In every degree, the Euler characteristic of the polarized fibre of the
total family equals that of the degree-d zero scheme on the field extension. -/
theorem pencilFieldMember_polarizedFibre (hf : IsProjectiveMorphism f) (t : K) :
    let B := (Scheme.Modules.pullback (aₖ)).obj A
    let s := pencilFieldMember f A m L G H t
    let J := @AlgebraicGeometry.zeroScheme _ (natTensorPow B (1 + m)) (isInvertibleModule_natTensorPow B _) (s.eval (op ⊤))
    let I := intrinsicTotalIdeal f A m L G H
    let q := intrinsicTotalProjection f A m L G H
    let M := (Scheme.Modules.pullback (I.subschemeι ≫ (p₁))).obj A
    have : IsProper q := isProper_of_isProjectiveMorphism q (intrinsicTotalProjection_projective f A m L G H hf)
    have : IsProper (bₖ) := isProper_of_isProjectiveMorphism (bₖ) (hf.baseChange (uₖ))
    have := LocallyOfFiniteType.isLocallyNoetherian (bₖ)
    ∃ (i : J.subscheme ⟶ I.subscheme) (sq : IsPullback i (J.subschemeι ≫ (bₖ)) q (pencilFieldParameter (k := k) t)),
      ∀ j : ℕ, pencilFibreEuler q M i _ sq j = memberTwistEuler (bₖ) B (1 + m) s (j : ℤ) := by
  intro B s J I q M hq hb hloc
  obtain ⟨i, sq, hi⟩ := pencilFieldMember_cartesian f A m L G H t
  refine ⟨i, sq, fun j ↦ ?_⟩
  let h := J.subschemeι ≫ (bₖ)
  have : IsProper h := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) sq hq
  have := restrictedPower_coherent h i M (j : ℤ)
  have := restrictedPower_coherent h J.subschemeι B (j : ℤ)
  exact eulerCharacteristic_eq_of_iso K h (pencilRestrictedPowerIso i (I.subschemeι ≫ (p₁)) J.subschemeι (aₖ) hi A j)

/-- The zero scheme of the original section is cartesian over the ground-field
parameter, with its original inclusion in the ambient scheme. -/
theorem pencilGroundMember_cartesian (t : k) :
    let c := f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom t)
    let σ := intrinsicPencilMember A m L G H c
    let J := @AlgebraicGeometry.zeroScheme X _ (isInvertibleModule_natTensorPow A (1 + m)) (σ.eval (op ⊤))
    let I := intrinsicTotalIdeal f A m L G H
    ∃ i : J.subscheme ⟶ I.subscheme,
      IsPullback i (J.subschemeι ≫ f) (intrinsicTotalProjection f A m L G H) (pencilParameter t) ∧
      i ≫ I.subschemeι ≫ (p₁) = J.subschemeι := by
  intro c σ J I
  obtain ⟨i, sq, hi⟩ := pencilFibre_of_comap (pencilParameterGraph_cartesian f t) I J
    (intrinsicTotalIdeal_at f A m L G H t)
  exact ⟨i, sq, by rw [← Category.assoc, hi, Category.assoc,
    show pencilParameterGraph f t ≫ (p₁) = 𝟙 _ from pullback.lift_fst .., Category.comp_id]⟩

/-- The ground-field member uses the original sections on X itself. Its
polarization is the restriction of the total polarization in every degree. -/
theorem pencilGroundMember_polarizedFibre (hf : IsProjectiveMorphism f) (t : k) :
    let c := f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom t)
    let σ := intrinsicPencilMember A m L G H c
    let J := @AlgebraicGeometry.zeroScheme X _ (isInvertibleModule_natTensorPow A (1 + m)) (σ.eval (op ⊤))
    let I := intrinsicTotalIdeal f A m L G H
    let q := intrinsicTotalProjection f A m L G H
    let M := (Scheme.Modules.pullback (I.subschemeι ≫ (p₁))).obj A
    have : IsProper q := isProper_of_isProjectiveMorphism q (intrinsicTotalProjection_projective f A m L G H hf)
    have : IsProper f := isProper_of_isProjectiveMorphism f hf
    have := LocallyOfFiniteType.isLocallyNoetherian f
    ∃ (i : J.subscheme ⟶ I.subscheme) (sq : IsPullback i (J.subschemeι ≫ f) q (pencilParameter t)),
      ∀ j : ℕ, pencilFibreEuler q M i _ sq j = memberTwistEuler f A (1 + m) σ (j : ℤ) := by
  intro c σ J I q M hq hf' hn
  obtain ⟨i, sq, hi'⟩ := pencilGroundMember_cartesian f A m L G H t
  refine ⟨i, sq, fun j ↦ ?_⟩
  let h := J.subschemeι ≫ f
  have : IsProper h := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) sq hq
  have := restrictedPower_coherent h i M (j : ℤ)
  have := restrictedPower_coherent h J.subschemeι A (j : ℤ)
  let p := I.subschemeι ≫ (p₁)
  let B := tensorPowModule X A (j : ℤ)
  let eqv : (Scheme.Modules.pullback i).obj (tensorPowModule I.subscheme M (j : ℤ)) ≅ (Scheme.Modules.pullback J.subschemeι).obj B :=
    (Scheme.Modules.pullback i).mapIso (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso p A j).symm ≪≫
      (Scheme.Modules.pullbackComp i p).app B ≪≫ eqToIso (congrArg (fun a ↦ (Scheme.Modules.pullback a).obj B) hi')
  exact eulerCharacteristic_eq_of_iso k h eqv

end DimensionGrowth.Katz
