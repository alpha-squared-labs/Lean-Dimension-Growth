/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricFirstCohomology
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Exact
public import TauCeti.Algebra.Homology.HomologicalComplex.Acyclic
public import Mathlib.Algebra.Homology.Augment

/-! Affine étale charts detect surjectivity on sections when the kernel is
Čech-acyclic on every affine chart. This class contains injectives and is
closed under cokernels in short exact sequences with both earlier terms in it. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex TauCeti.CategoryTheory
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleField
namespace DimensionGrowth.EtaleCech
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Z : Scheme.{0}} (R : Type) [CommRing R]
abbrev chartRestriction (T : Z.Etale) :=
  (stageSite T).sheafPushforwardContinuous (ModuleCat.{0} R) T.left.smallEtaleTopology Z.smallEtaleTopology
def chartRestrictionIso (T : Z.Etale) : arithmeticPullback T.hom (ModuleCat.{0} R) ≅ chartRestriction R T :=
  let adj : stageSite T ⊣ etaleBaseChange T.hom := MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ T.hom T.prop trivial
  adj.sheafPullbackIso (ModuleCat.{0} R) T.left.smallEtaleTopology Z.smallEtaleTopology
instance chartRestriction_additive (T : Z.Etale) : (chartRestriction R T).Additive := ⟨rfl⟩

def affineCechAcyclic : ObjectProperty (Sheaf Z.smallEtaleTopology (ModuleCat.{0} R)) := fun F ↦
  ∀ (T : Z.Etale) [IsAffine T.left] {α : Type} [Finite α] (U : α → T.left.Etale) [∀ i, IsAffine (U i).left] (n : ℕ),
    ((cechComplexFunctor U).obj ((chartRestriction R T).obj F).obj).ExactAt (n+1)

instance affineCechAcyclic_iso : (affineCechAcyclic (Z := Z) R).IsClosedUnderIsomorphisms where
  of_iso e h T _ _ _ U _ n :=
    (exactAt_iff_of_quasiIsoAt ((cechComplexFunctor U).mapIso
      ((sheafToPresheaf _ _).mapIso ((chartRestriction R T).mapIso e))).hom _).1 (h T U n)

theorem affineCechAcyclic_injective (F : Sheaf Z.smallEtaleTopology (ModuleCat.{0} R)) [Injective F] :
    affineCechAcyclic R F := by
  intro T _ α _ U _ n
  let e := (chartRestrictionIso R T).app F
  exact (exactAt_iff_of_quasiIsoAt ((cechComplexFunctor U).mapIso ((sheafToPresheaf _ _).mapIso e)).hom _).1
    (etaleStage_exact T F U n)

variable {R}
theorem chartRestriction_shortExact (T : Z.Etale) (S : ShortComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} R)))
    (hs : S.ShortExact) : (S.map (chartRestriction R T)).ShortExact := by
  let e := chartRestrictionIso R T
  have l := EtaleNearbyCycles.pullback_finiteLimits (R := R) T.hom
  have : PreservesFiniteLimits (chartRestriction R T) := preservesFiniteLimits_of_natIso e
  have : PreservesColimitsOfSize.{0,0} (arithmeticPullback T.hom (ModuleCat.{0} R)) :=
    ((etaleBaseChange T.hom).sheafAdjunctionContinuous _ _ _).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits (chartRestriction R T) := preservesFiniteColimits_of_natIso e
  have : Mono S.f := hs.mono_f
  have : Epi S.g := hs.epi_g
  exact hs.map _

theorem affineCech_epi (S : ShortComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} R)))
    (hs : S.ShortExact) (h : affineCechAcyclic R S.X₁) (T : Z.Etale) [IsAffine T.left] : Epi (S.g.hom.app (op T)) := by
  let S' := S.map (chartRestriction R T)
  have ep := epi_sections_of_cechExact S' (chartRestriction_shortExact T S hs) (fun U ↦ h T U 0)
  let e : (stageSite T).obj (baseObject T.left) ≅ T := MorphismProperty.Over.isoMk (Iso.refl _) (by change 𝟙 _ ≫ (𝟙 _ ≫ T.hom) = T.hom; simp)
  let a := e.hom.op
  have nat := S.g.hom.naturality a
  have : Epi (S.g.hom.app (op ((stageSite T).obj (baseObject T.left)))) := ep
  have hc : Epi (S.X₂.obj.map a ≫ S.g.hom.app (op ((stageSite T).obj (baseObject T.left)))) := by
    have : IsIso (S.X₂.obj.map a) := inferInstanceAs (IsIso (S.X₂.obj.map e.hom.op))
    infer_instance
  rw [nat] at hc
  have : IsIso (S.X₃.obj.map a) := inferInstanceAs (IsIso (S.X₃.obj.map e.hom.op))
  have epT : Epi ((S.g.hom.app (op T) ≫ S.X₃.obj.map a) ≫ inv (S.X₃.obj.map a)) := inferInstance
  simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using epT

theorem affineCech_shortExact (S : ShortComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} R)))
    (hs : S.ShortExact) (h : affineCechAcyclic R S.X₁)
    (T : Z.Etale) [IsAffine T.left] {α : Type} [Finite α]
    (U : α → T.left.Etale) [∀ a, IsAffine (U a).left] :
    (S.map (chartRestriction R T ⋙ sheafToPresheaf _ _ ⋙ cechComplexFunctor U)).ShortExact := by
  let E := sheafToPresheaf T.left.smallEtaleTopology (ModuleCat R) ⋙ cechComplexFunctor U
  let S' := S.map (chartRestriction R T)
  have H := chartRestriction_shortExact T S hs
  have : Mono S'.f := H.mono_f
  have hm : Mono (E.map S'.f) := inferInstance
  have he : Epi (E.map S'.g) := by
    apply HomologicalComplex.epi_of_epi_f
    intro n
    change Epi (((cechComplexFunctor U).map S'.g.hom).f n)
    rw [cechComplexFunctor_map_f]
    have (a : Fin (n+1) → α) : Epi (S'.g.hom.app (op (∏ᶜ fun j ↦ U (a j)))) := by
      let W := ∏ᶜ fun j ↦ U (a j)
      have : IsAffine ((stageSite T).obj W).left := by
        change IsAffine W.left
        exact affine_etale_finProduct (X := T.left) (n+1) (fun j ↦ U (a j)) (fun j ↦ inferInstance)
      exact affineCech_epi S hs h ((stageSite T).obj W)
    infer_instance
  change (S'.map E).ShortExact
  exact ShortComplex.ShortExact.mk' (H.exact.map_of_mono_of_preservesKernel E inferInstance inferInstance) hm he

theorem affineCechAcyclic_quotient (S : ShortComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} R)))
    (hs : S.ShortExact) (hF : affineCechAcyclic R S.X₁) (hG : affineCechAcyclic R S.X₂) :
    affineCechAcyclic R S.X₃ := by
  intro T _ α _ U _ n
  let h := affineCech_shortExact S hs hF T U
  apply (exactAt_iff_isZero_homology _ _).2
  exact (h.homology_exact₃ (n+1) (n+2) rfl).isZero_X₂ ((hG T U n).isZero_homology.eq_of_src _ _)
    ((hF T U (n+1)).isZero_homology.eq_of_tgt _ _)

/-- On an affine base, taking global sections is exact on short exact
sequences whose kernel belongs to the affine Čech-acyclic class. -/
theorem affineCech_sections_shortExact [IsAffine Z]
    (S : ShortComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} R))) (hs : S.ShortExact)
    (h : affineCechAcyclic R S.X₁) :
    (S.map ((sheafSections Z.smallEtaleTopology (ModuleCat R)).obj (op (baseObject Z)))).ShortExact := by
  let G := (sheafSections Z.smallEtaleTopology (ModuleCat R)).obj (op (baseObject Z))
  have : PreservesFiniteLimits G := inferInstanceAs (PreservesFiniteLimits
    (sheafToPresheaf Z.smallEtaleTopology (ModuleCat R) ⋙ (evaluation _ _).obj (op (baseObject Z))))
  have : Mono S.f := hs.mono_f
  have : IsAffine (baseObject Z).left := inferInstanceAs (IsAffine Z)
  exact ShortComplex.ShortExact.mk' (hs.exact.map_of_mono_of_preservesKernel G inferInstance inferInstance)
    (inferInstanceAs (Mono (G.map S.f))) (affineCech_epi S hs h (baseObject Z))

/-- All positive right derived functors of sections vanish on an affine
Čech-acyclic sheaf. Apply sections to the augmented injective resolution. -/
theorem affineCech_positiveCohomology [IsAffine Z]
    (F : Sheaf Z.smallEtaleTopology (ModuleCat.{0} R)) (h : affineCechAcyclic R F) (n : ℕ) :
    IsZero (((((sheafSections Z.smallEtaleTopology (ModuleCat R)).obj (op (baseObject Z))).rightDerived
      (n+1)).obj F)) := by
  let I := injectiveResolution F
  let G := (sheafSections Z.smallEtaleTopology (ModuleCat R)).obj (op (baseObject Z))
  let Q := CochainComplex.augment I.cocomplex (I.ι.f 0) I.ι_f_zero_comp_complex_d
  have hQ : Q.Acyclic := by
    rintro (_ | _ | j)
    · rw [exactAt_iff' Q 0 0 1 (by simp) (by simp), ShortComplex.exact_iff_mono _ (by simp)]
      exact inferInstanceAs (Mono (I.ι.f 0))
    · exact (exactAt_iff' Q 0 1 2 (by simp) (by simp)).2 I.exact₀
    · exact (exactAt_iff' Q (j+1) (j+2) (j+3) (by simp) (by simp)).2 (I.exact_succ j)
  have hp : ∀ j, affineCechAcyclic R (Q.X j)
    | 0 => h
    | j+1 => affineCechAcyclic_injective R (I.cocomplex.X j)
  have ac := HomologicalComplex.Acyclic.map_of_shortExact G (affineCechAcyclic R)
    (fun S hs h₁ h₂ ↦ affineCechAcyclic_quotient S hs h₁ h₂)
    (fun S hs h₁ _ ↦ affineCech_sections_shortExact S hs h₁) hQ hp
  let M := G.mapHomologicalComplex (ComplexShape.up ℕ)
  have ex := (exactAt_iff' (M.obj Q) (n+1) (n+2) (n+3) (by simp) (by simp)).1 (ac (n+2))
  exact IsZero.of_iso (((exactAt_iff' (M.obj I.cocomplex) n (n+1) (n+2) (by simp) (by simp)).2 ex).isZero_homology)
    (I.isoRightDerivedObj G (n+1))

/-- Finite biproducts of affine Čech-acyclic sheaves are affine Čech-acyclic. -/
theorem affineCechAcyclic_biprod {Z : Scheme.{0}} (F G : Sheaf Z.smallEtaleTopology (ModuleCat.{0} R))
    (hF : affineCechAcyclic R F) (hG : affineCechAcyclic R G) : affineCechAcyclic R (F ⊞ G) := by
  intro T _ α _ U _ n
  let E := chartRestriction R T ⋙ sheafToPresheaf _ _ ⋙ cechComplexFunctor U
  let h := ((ShortComplex.Splitting.ofHasBinaryBiproduct F G).map E).shortExact
  exact (exactAt_iff_isZero_homology _ _).2 ((h.homology_exact₂ (n+1)).isZero_X₂
    ((hF T U n).isZero_homology.eq_of_src _ _) ((hG T U n).isZero_homology.eq_of_tgt _ _))

end DimensionGrowth.EtaleCech
