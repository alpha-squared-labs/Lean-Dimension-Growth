/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationSmoothPuncturedLine
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.Cover

/-! Eliminate the original phase coordinate in the whole Artin–Schreier
cover, then restrict the resulting equivalence to the actual omitted
equation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Fintype k] {S : Type} [CommRing S]
local notation "T₀" => (Polynomial.X^Fintype.card k - Polynomial.X:S[X])
local notation "E₀" => Stacks.ArtinSchreier.Ring k (Polynomial.X:S[X])
local notation "z₀" => AdjoinRoot.root (poly k (Polynomial.X:S[X]))
local notation "A₀" => Spec (.of (S[X]))
local notation "π₀" => Spec.algebraMap S (S[X])
local notation "O₀" g:arg => (show (Spec (.of (S[X]))).Opens from PrimeSpectrum.basicOpen g)

/-- The whole additive cover of the standard coordinate is itself a
polynomial line. Its map to the old line is substitution by `z^q-z`. -/
theorem normalizationAdditive_coordinate :
    ∃ e : E₀ ≃+* S[X], ∀ f : S[X], e (algebraMap (S[X]) E₀ f)=f.comp (T₀) := by
  let a := compRingHom (T₀)
  have rel : (poly k (Polynomial.X:S[X])).eval₂ a Polynomial.X=0 := by
    simp only [poly,eval₂_sub,eval₂_pow,eval₂_X,eval₂_add,eval₂_C]
    change Polynomial.X^Fintype.card k - (Polynomial.X + (Polynomial.X:S[X]).comp (T₀))=0
    rw [X_comp]; abel
  let toNew := AdjoinRoot.lift a Polynomial.X rel
  have base (x : S[X]) : toNew (algebraMap (S[X]) E₀ x)=x.comp (T₀) := AdjoinRoot.lift_of rel
  have root : toNew (z₀)=Polynomial.X := AdjoinRoot.lift_root rel
  let b := (algebraMap (S[X]) E₀).comp (Polynomial.C : S →+* S[X])
  let back := eval₂RingHom b (z₀)
  have rootEq : (z₀)^Fintype.card k-(z₀)=algebraMap (S[X]) E₀ Polynomial.X := by
    rw [root_pow_card,add_sub_cancel_left]
  have baseBack : back.comp a=algebraMap (S[X]) E₀ := by
    apply Polynomial.ringHom_ext
    · intro r; simp [back,b,a]
    · change back ((Polynomial.X:S[X]).comp (T₀))=_
      rw [X_comp,map_sub,map_pow,show back Polynomial.X=(z₀) from eval₂_X ..]
      exact rootEq
  have left : back.comp toNew=RingHom.id E₀ := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro f
      change back (toNew (algebraMap (S[X]) E₀ f))=_
      rw [base]
      exact DFunLike.congr_fun baseBack f
    · change back (toNew (z₀))=_
      rw [root]; exact eval₂_X ..
  have right : toNew.comp back=RingHom.id (S[X]) := by
    apply Polynomial.ringHom_ext
    · intro r
      change toNew (eval₂ b (z₀) (Polynomial.C r))=_
      rw [eval₂_C]; exact (base _).trans (C_comp ..)
    · change toNew (eval₂ b (z₀) Polynomial.X)=_
      rw [eval₂_X,root]; rfl
  exact ⟨RingEquiv.ofRingHom toNew back right left,base⟩

/-- The canonical pullback of the cover along the original principal
open is the principal open of the pulled-back reduced marking, over
the original parameter ring. This applies also to repeated roots in G. -/
theorem normalizationAdditive_openIso (G q : S[X]) (div : q ∣ G) {n : ℕ} (pow : G ∣ q^n) :
    let c := coverHom k (S[X]) Polynomial.X
    let U : (A₀).Opens := O₀ G
    let V : (A₀).Opens := O₀ (q.comp (T₀))
    ∃ e : pullback c U.ι ≅ V.toScheme, e.hom ≫ V.ι ≫ (π₀)=pullback.snd c U.ι ≫ U.ι ≫ (π₀) := by
  intro c U V
  obtain ⟨a,af⟩ := normalizationAdditive_coordinate k (S:=S)
  let i := Spec.map a.toCommRingCatIso.hom
  have : IsIso i := by dsimp only [i]; infer_instance
  let t := Spec.map (CommRingCat.ofHom (compRingHom (T₀)))
  have old : i ≫ c=t := by
    change Spec.map _ ≫ Spec.map _=_
    rw [←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext af))
  have scal : t ≫ (π₀)=(π₀) := by
    rw [Spec.algebraMap,←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ C_comp ..))
  let h := V.ι ≫ i
  have points (v : A₀) : t v ∈ U ↔ v ∈ V := by
    change (compRingHom (T₀) G ∉ v.asIdeal) ↔ compRingHom (T₀) q ∉ v.asIdeal
    apply not_congr
    constructor
    · intro l
      apply v.isPrime.mem_of_pow_mem n
      exact v.asIdeal.mem_of_dvd (by simpa only [map_pow] using _root_.map_dvd (compRingHom (T₀)) pow) l
    · exact v.asIdeal.mem_of_dvd (_root_.map_dvd (compRingHom (T₀)) div)
  have range : Set.range (pullback.fst c U.ι)=Set.range h := by
    rw [Scheme.Pullback.range_fst,Scheme.Opens.range_ι]
    ext x
    obtain ⟨v,rfl⟩ := (asIso i).hom.homeomorph.surjective x
    change c (i v) ∈ U ↔ _
    rw [←Scheme.Hom.comp_apply,old,points]
    exact ⟨fun hv ↦ ⟨⟨v,hv⟩,rfl⟩,fun ⟨w,hw⟩ ↦ (i.isOpenEmbedding.injective hw) ▸ w.2⟩
  let e := IsOpenImmersion.isoOfRangeEq (pullback.fst c U.ι) h range
  have fac : e.hom ≫ h=pullback.fst c U.ι := IsOpenImmersion.isoOfRangeEq_hom_fac .. 
  refine ⟨e,?_⟩
  calc
    e.hom ≫ V.ι ≫ (π₀) = (e.hom ≫ h) ≫ c ≫ (π₀) := by simp only [h,Category.assoc,←Category.assoc i c,old,scal]
    _ = _ := by rw [fac,←Category.assoc,pullback.condition,Category.assoc]

end DimensionGrowth.Fourier
