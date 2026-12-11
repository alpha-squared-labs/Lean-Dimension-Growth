/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneUnitDeckCover
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerFiniteCompactification
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseCoverCompactification

/-! A simultaneous arithmetic compactification of the square-root and
Artin–Schreier covers. The finite map on compactifications pulls back to
the given two-root cover over the whole unit chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.Deligne
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem compactifyPhaseGraph_left {U S Y : Scheme.{0}} [TopologicalSpace.NoetherianSpace U]
    (f : U ⟶ S) (M : TauCeti.Compactification f) (p : Y ⟶ S) (a : U ⟶ Y) (hw : a ≫ p = f) :
    let G := compactifyPhaseGraph f M p a hw
    ∃ c : G.Xbar ⟶ M.Xbar, G.j ≫ c = M.j := by
  let v := pullback.lift M.j a (M.obj.ι_π.trans hw.symm)
  refine ⟨v.imageι ≫ pullback.fst M.p p, ?_⟩
  change v.toImage ≫ v.imageι ≫ _ = _
  rw [← Category.assoc,Scheme.Hom.toImage_imageι]
  exact pullback.lift_fst ..

variable (k E : Type) [Field k] [Fintype k] [Field E] [Algebra k E] [NeZero (2 : E)]
    {R : Type} [CommRing R] [Algebra E R] [Algebra.FiniteType E R] (r s : R)
local notation "T" => Cover k r
local notation "A" => deckPairRing k r s
local notation "f" => Spec.algebraMap E R

theorem unitDeckCover_compactification (unit : IsUnit s) :
    ∃ (M : TauCeti.Compactification (f)) (W : Scheme.{0}) (i : Spec (.of (A)) ⟶ W) (g : W ⟶ M.Xbar),
      IsOpenImmersion i ∧ IsFinite g ∧ IsPullback (Spec.algebraMap R (A)) i M.j g := by
  let P : E[X] := 1
  let L := Localization.Away P
  let t := algebraMap E[X] L X
  let φ : L →+* R := IsLocalization.Away.lift P (g := (aeval r : E[X] →ₐ[E] R).toRingHom) (by simp [P])
  let := φ.toAlgebra
  have val : algebraMap L R t = r := by
    change φ (algebraMap E[X] L X) = r
    simp [φ,IsLocalization.Away.lift_eq]
  let a := Spec.map (CommRingCat.ofHom φ)
  let U := parameterCompactification E P
  let u := Spec.algebraMap L (Cover k t)
  obtain ⟨dom,fin,et⟩ := generatorCover_properties E k P (by simp [P])
  have : IsFinite u := fin
  have : Etale u := et
  have : IsIntegral (Spec (.of (Cover k t))) := dom
  let b := (u ≫ U.j).fromNormalization
  let : IsFinite b := parameterCover_normalization_finite E P u
  have cart := (AffineEtaleStalk.etaleChartBasePullback (coverBaseChart (k := k) t r val)).paste_horiz
    (finiteCoverNormalization_isPullback u U.j)
  have base : a ≫ parameterStructure P = f := by
    unfold parameterStructure parameterInclusion
    simp only [a,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun c ↦ by
      change φ (algebraMap E[X] L (C c)) = algebraMap E R c
      simp [φ,IsLocalization.Away.lift_eq]
  obtain ⟨M,Y,v,h,openK,finiteK,sqK⟩ := KummerSign.finiteCompactification E s unit
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing E R
  have hw : (a ≫ U.j) ≫ U.p = f := by rw [Category.assoc,U.obj.ι_π]; exact base
  let G := compactifyPhaseGraph (f) M U.p (a ≫ U.j) hw
  let N := TauCeti.Compactification.ofHom G.j (G.p ≫ U.p)
    (show G.j ≫ G.p ≫ U.p = (f) by rw [← Category.assoc,G.obj.ι_π,hw])
  obtain ⟨c,hc⟩ := compactifyPhaseGraph_left (f) M U.p (a ≫ U.j) hw
  change IsPullback _ (Spec.algebraMap R (T)) b (a ≫ U.j) at cart
  rw [← G.obj.ι_π] at cart
  obtain ⟨Z,i,g,oi,fg,addCart⟩ := finiteCover_overPhaseGraph G.j G.p b _ cart
  have baseCart := (AffineEtaleStalk.etaleChartBasePullback
    (KummerSign.coverBaseChange (B := T) s (algebraMap R (T) s) rfl)).paste_horiz sqK.flip
  change IsPullback _ (Spec.algebraMap (T) (A)) h ((Spec.algebraMap R (T)) ≫ M.j) at baseCart
  have path : i ≫ g ≫ c = (Spec.algebraMap R (T)) ≫ M.j := by
    rw [← Category.assoc,← addCart.w,Category.assoc,hc]
  rw [← path] at baseCart
  obtain ⟨W,w,l,ow,fl,rootCart⟩ := finiteCover_overPhaseGraph i (g ≫ c) h _ baseCart
  refine ⟨N,W,w,l ≫ g,ow,inferInstance,?_⟩
  have joined := rootCart.paste_horiz addCart
  have eq : Spec.algebraMap (T) (A) ≫ Spec.algebraMap R (T) = Spec.algebraMap R (A) := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    rfl
  rwa [eq] at joined

end DimensionGrowth.Deligne
