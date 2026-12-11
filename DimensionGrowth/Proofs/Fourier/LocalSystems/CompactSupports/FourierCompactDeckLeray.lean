/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseFiniteProjection
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDeckComparison
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDeckComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportFunctoriality.DirectImageCompCoherence

/-! The Leray comparison in the Fourier phase splitting commutes with
the base change action of an automorphism of its compactification square. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ]
local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "pb" f:arg => etaleModuleDerivedInverseImageGeneral.{0,0} Λ f
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "lr" => etaleModuleDerivedDirectImageUnboundedLerayIso.{0,0} Λ
local notation "bc" => etaleModuleDerivedBaseChangeGeneral.{0,0} Λ

section Tower
variable {X Y S : Scheme.{0}} (f : X ⟶ Y) (j : Y ⟶ S) (m : X ⟶ S) (w : m = f ≫ j)

/-- The Leray isomorphism in the phase projector is the composition
isomorphism occurring in vertical base change pasting. -/
theorem phaseLeray_eq_compIso : (lr) f j m w = etaleModuleDerivedDirectImageUnboundedDerivedCompIso.{0,0} Λ f j m w := by
  have units : etaleModuleDerivedDirectImageUnboundedLerayUnit.{0,0} Λ f j m w =
      etaleModuleDerivedDirectImageUnboundedDerivedCompUnit.{0,0} Λ f j m w := by
    apply NatTrans.ext
    funext K
    simp only [etaleModuleDerivedDirectImageUnboundedLerayUnit,etaleModuleDerivedDirectImageUnboundedDerivedCompUnit,
      NatTrans.comp_app,Functor.associator_hom_app,Functor.associator_inv_app,Category.id_comp,Category.comp_id]
    rfl
  unfold etaleModuleDerivedDirectImageUnboundedLerayIso etaleModuleDerivedDirectImageUnboundedDerivedCompIso
  congr 1

variable (a : X ⟶ X) (b : Y ⟶ Y) (t : S ⟶ S)
    (ha : a ≫ f = f ≫ b) (hb : b ≫ j = j ≫ t) (hm : a ≫ m = m ≫ t)

/-- Read vertical pasting through the actual Leray isomorphism, with a
coefficient object evaluated at both ends. -/
theorem phaseLeray_baseChange (E : DerivedCategory (sh X)) :
    (pb t).map (((lr) f j m w).hom.app E) ≫
      ((bc) j t b j hb).app ((pf f).obj E) ≫ (pf j).map (((bc) f b a f ha).app E) =
    ((bc) m t a m hm).app E ≫ ((lr) f j m w).hom.app ((pb a).obj E) := by
  let e := ((lr) f j m w).app ((pb a).obj E)
  have paste := NatTrans.congr_app (etaleModuleDerivedBaseChange_vComp.{0,0} Λ f j m w t b a f j m w ha hb hm) E
  simp only [NatTrans.comp_app,Functor.whiskerRight_app,Functor.whiskerLeft_app,Functor.associator_hom_app,
    Functor.associator_inv_app,Category.id_comp,← phaseLeray_eq_compIso] at paste
  symm
  apply (Iso.eq_comp_inv e).1
  simp only [Category.assoc]
  exact paste

end Tower

section Compactification
variable {V U X S : Scheme.{0}} (f : V ⟶ U) (j : U ⟶ S) (i : V ⟶ X) (π : X ⟶ S)
    (w : f ≫ j = i ≫ π) (a : V ⟶ V) (b : U ⟶ U) (d : X ⟶ X) (t : S ⟶ S)
    (hf : a ≫ f = f ≫ b) (hj : b ≫ j = j ≫ t) (hi : a ≫ i = i ≫ d) (hπ : d ≫ π = π ≫ t)
local notation "L" => ((lr) f j (f ≫ j) rfl).symm ≪≫ (lr) i π (f ≫ j) w
local notation "B" v:arg e:arg h:arg => (bc) v t e v h
local notation "top" v:arg e:arg h:arg => (bc) v e a v h

/-- Both factorizations of the compactification induce the same base
change map, under the Leray comparison used in the phase splitting. -/
theorem phaseCompactLeray_baseChange (E : DerivedCategory (sh V)) :
    (pb t).map ((L).hom.app E) ≫ ((B π d hπ)).app ((pf i).obj E) ≫ (pf π).map (((top i d hi)).app E) =
      ((B j b hj)).app ((pf f).obj E) ≫ (pf j).map (((top f b hf)).app E) ≫ (L).hom.app ((pb a).obj E) := by
  let e := ((lr) f j (f ≫ j) rfl).app E
  let e' := ((lr) f j (f ≫ j) rfl).app ((pb a).obj E)
  let k := ((lr) i π (f ≫ j) w).app E
  let k' := ((lr) i π (f ≫ j) w).app ((pb a).obj E)
  have hm : a ≫ (f ≫ j) = (f ≫ j) ≫ t := by rw [← Category.assoc,hf,Category.assoc,hj,Category.assoc]
  let q := ((bc) (f ≫ j) t a (f ≫ j) hm).app E
  let A := ((B j b hj)).app ((pf f).obj E) ≫ (pf j).map (((top f b hf)).app E)
  let D := ((B π d hπ)).app ((pf i).obj E) ≫ (pf π).map (((top i d hi)).app E)
  have h : (pb t).map e.hom ≫ A = q ≫ e'.hom := phaseLeray_baseChange Λ f j (f ≫ j) rfl a b t hf hj hm E
  have h' : (pb t).map k.hom ≫ D = q ≫ k'.hom := phaseLeray_baseChange Λ i π (f ≫ j) w a d t hi hπ hm E
  change (pb t).map (e.inv ≫ k.hom) ≫ D = _
  rw [← Category.assoc (((B j b hj)).app _)]
  change _ = A ≫ e'.inv ≫ k'.hom
  apply (cancel_epi ((pb t).mapIso e).hom).mp
  change (pb t).map e.hom ≫ _ = (pb t).map e.hom ≫ _
  rw [← Category.assoc,← (pb t).map_comp,e.hom_inv_id_assoc,h',← Category.assoc ((pb t).map e.hom),h,
    Category.assoc,e'.hom_inv_id_assoc]

/-- The same Leray square carries any particular upstairs descent map
to its pushforward in either factorization. -/
theorem phaseCompactLeray_descent (E : DerivedCategory (sh V)) (u : (pb a).obj E ⟶ E) :
    (pb t).map ((L).hom.app E) ≫ ((B π d hπ)).app ((pf i).obj E) ≫ (pf π).map
      (((top i d hi)).app E ≫ (pf i).map u) =
    (((B j b hj)).app ((pf f).obj E) ≫ (pf j).map (((top f b hf)).app E ≫ (pf f).map u)) ≫
      (L).hom.app E := by
  have nat := (L).hom.naturality u
  change (pf j).map ((pf f).map u) ≫ (L).hom.app E = (L).hom.app _ ≫ (pf π).map ((pf i).map u) at nat
  have paste := phaseCompactLeray_baseChange Λ f j i π w a b d t hf hj hi hπ E
  simp only [Functor.map_comp,Category.assoc,nat]
  simpa only [Category.assoc] using congrArg (· ≫ (pf π).map ((pf i).map u)) paste

end Compactification
section Cartesian
variable {V U X S W Y : Scheme.{0}} (j : U ⟶ S) (b : X ⟶ S) (i : V ⟶ X) (v : V ⟶ U)
    (sq : IsPullback i v b j) (d : X ≅ X) (hd : d.hom ≫ b = b)
    (f : V ⟶ W) (h : W ⟶ Y) (π : X ⟶ Y) (w : f ≫ h = i ≫ π)
    (hf : cartesianDeckLift sq d hd ≫ f = f) (hπ : d.hom ≫ π = π)
local notation "a" => cartesianDeckLift sq d hd
local notation "L" => ((lr) f h (f ≫ h) rfl).symm ≪≫ (lr) i π (f ≫ h) w
local notation "idSq" f₀:arg => (Category.id_comp f₀).trans (Category.comp_id f₀).symm
local notation "over" h₀:arg f₀:arg => (h₀).trans (Category.comp_id f₀).symm

/-- For the Cartesian action on the compactified chart, the Leray map
identifies the two base-change actions of the same interior translation.
The coefficient descent is the canonical pullback of the original input. -/
theorem phaseCartesianDeck_leray (K : DerivedCategory (sh U)) :
    let E := (pb v).obj K
    let u := (deckPullbackAt Λ v (a) (cartesianDeckLift_snd sq d hd) K).hom
    (pb (𝟙 Y)).map ((L).hom.app E) ≫ ((bc) π (𝟙 Y) d.hom π (over hπ π)).app ((pf i).obj E) ≫
      (pf π).map (cartesianDeckDirectImage Λ j b i v sq d hd K) =
    (((bc) h (𝟙 Y) (𝟙 W) h (idSq h)).app ((pf f).obj E) ≫
      (pf h).map (((bc) f (𝟙 W) (a) f (over hf f)).app E ≫ (pf f).map u)) ≫ (L).hom.app E := by
  dsimp only [cartesianDeckDirectImage,cartesianDeckIso]
  exact phaseCompactLeray_descent Λ f h i π w (a) (𝟙 W) d.hom (𝟙 Y) (over hf f) (idSq h)
    (cartesianDeckLift_fst sq d hd) (over hπ π) ((pb v).obj K)
    (deckPullbackAt Λ v (a) (cartesianDeckLift_snd sq d hd) K).hom

end Cartesian
end DimensionGrowth.Fourier
