/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationOpenTame
import StacksFrontier.AlgebraicGeometry.Blowup.ClassifyingMorphism
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeSmoothBaseChange
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameCovers.RegularDivisorNormalization

/-! Relative geometry of the actual normalization of a marked curve
with affine line coordinates around all its points. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Type} [CommRing S] {X : Scheme.{0}}

/-- Every point has an open neighbourhood with an étale coordinate
in which the marked locus is the pullback of a monic separable
equation. Different coordinate opens may have different equations. -/
def normalizationMarkedLineCoordinates (p : X ⟶ Spec (.of S)) (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (W : Scheme.{0}) (w : W ⟶ X) (_ : IsOpenImmersion w) (z : W) (_ : w z=x)
    (a : W ⟶ Spec (.of (S[X]))) (_ : Etale a) (g : S[X]),
    g.Monic ∧ g.Separable ∧ w ≫ p=a ≫ Spec.algebraMap S (S[X]) ∧
      w ⁻¹' (D.support : Set X)=a ⁻¹' ((normalizationLineMark g).support : Set _)

/-- A finite étale cover of the complement in a marked relative
curve, tame along the regular marking, has relatively smooth
normalization and relatively étale reduced boundary. -/
theorem normalizationMarkedCurve_relative (k : Type) [Field k] [Algebra k S] [_root_.IsReduced S]
    [IsLocallyNoetherian X] (p : X ⟶ Spec (.of S)) (D : X.IdealSheafData)
    (coords : normalizationMarkedLineCoordinates p D)
    (cart : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (reg : ∀ z : D.subscheme, IsRegularLocalRing (D.subscheme.presheaf.stalk z))
    {Y : Scheme.{0}} (f : Y ⟶ (D.support.compl : X.Opens)) [IsFinite f] [Etale f]
    (tame : Stacks.FundamentalGroup.IsTamelyRamifiedInCodimensionOne (Scheme.Opens.ι (D.support.compl : X.Opens)) f) :
    let F := f ≫ Scheme.Opens.ι (D.support.compl : X.Opens)
    let π := F.fromNormalization
    let B := (D.comap π).radical
    Smooth (π ≫ p) ∧ Etale (B.subschemeι ≫ π ≫ p) := by
  intro F π B
  apply normalizationRelative_of_pointCharts
  intro y
  obtain ⟨W,w,wo,z,hz,a,ae,g,mon,sep,ap,mark⟩ := coords (π y)
  have : IsLocallyNoetherian W := isLocallyNoetherian_of_isOpenImmersion w
  let I := D.comap w
  let O : X.Opens := D.support.compl
  let O' : W.Opens := I.support.compl
  have opens : O'=w ⁻¹ᵁ O := by ext v; change v ∉ I.support ↔ w v ∉ D.support; rw [Scheme.IdealSheafData.support_comap]; rfl
  obtain ⟨u,sq⟩ : ∃ u : O'.toScheme ⟶ O.toScheme, IsPullback u O'.ι O.ι w := by
    rw [opens]
    exact ⟨_,isPullback_morphismRestrict w O⟩
  let f' := pullback.snd f u
  let F' := f' ≫ O'.ι
  let π' := F'.fromNormalization
  let B' := (I.comap π').radical
  have ta := normalizationOpen_restrictTame D cart reg f tame w O'.ι u sq f' (pullback.fst f u)
    (IsPullback.of_hasPullback f u)
  have mark' : (I.support : Set W)=a ⁻¹' ((normalizationLineMark g).support : Set _) := by
    rw [Scheme.IdealSheafData.support_comap]; exact mark
  let iw := (D.comapIso w).hom ≫ pullback.snd w D.subschemeι
  have regular (v : I.subscheme) : IsRegularLocalRing (I.subscheme.presheaf.stalk v) :=
    (isRegularLocalRing_stalk_iff_of_isOpenImmersion iw v).mpr (reg _)
  obtain ⟨sm,et⟩ := normalizationEtaleLine_relative k a I g mon sep mark'
    (Stacks.Blowup.isEffectiveCartierDivisor_comap_of_isOpenImmersion D cart w) regular f' ta
  have above : IsPullback (pullback.fst f u) F' F w := (IsPullback.of_hasPullback f u).paste_vert sq
  let q := Scheme.Hom.normalizationSquareMap F F' (pullback.fst f u) w above.w
  have nsq : IsPullback q π' π w := isPullback_normalizationMap_of_smooth F w above
  have qopen : IsOpenImmersion q := MorphismProperty.of_isPullback (P:=@IsOpenImmersion) nsq.flip wo
  obtain ⟨l,hl⟩ : y ∈ Set.range (pullback.fst π w) := by rw [Scheme.Pullback.range_fst]; exact ⟨z,hz⟩
  have hits : q (nsq.isoPullback.inv l)=y := by rw [←Scheme.Hom.comp_apply,nsq.isoPullback_inv_fst,hl]
  have ideal : B.comap q=B' := by
    refine Scheme.IdealSheafData.eq_of_isReduced_subscheme_of_support_eq _ _
      (Scheme.IdealSheafData.isReduced_subscheme_comap _ q inferInstance) inferInstance
      (TopologicalSpace.Closeds.ext ?_)
    simp only [B,B',I,Scheme.IdealSheafData.support_comap,Scheme.IdealSheafData.support_radical,
      TopologicalSpace.Closeds.coe_preimage]
    change (q ≫ π) ⁻¹' (D.support : Set X)=(π' ≫ w) ⁻¹' (D.support : Set X)
    rw [nsq.w]
  have hproj : q ≫ π ≫ p=π' ≫ a ≫ Spec.algebraMap S (S[X]) := by rw [←Category.assoc,nsq.w,Category.assoc,ap]
  exact ⟨_,q,inferInstance,_,hits,_,B'.subschemeι,inferInstance,ideal.trans B'.ker_subschemeι.symm,
    by rw [hproj]; exact sm,by rw [hproj]; exact et⟩

end DimensionGrowth.Fourier
