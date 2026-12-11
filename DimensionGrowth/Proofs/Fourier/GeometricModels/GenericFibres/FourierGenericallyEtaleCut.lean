/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierEtalePresentationCut
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Bounded finite étale opens on components whose generic fibre lies in
an étale open of a fixed presentation. Ramification and higher-dimensional
fibres are allowed elsewhere in that presentation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial PrimeSpectrum Topology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {X : Scheme.{0}}

/-- If a specified base changed source lies in a monomorphic subobject of
the old source, it also computes the base change of the restriction. -/
private theorem restrictSource {V T W Y : Scheme.{0}} (j : W ⟶ X) [Mono j] (v : T ⟶ V)
    (a : T ⟶ W) (s : V ⟶ Y) (f : X ⟶ Y) (sq : IsPullback v (a ≫ j) s f) :
    IsPullback v a s (j ≫ f) := by
  apply IsPullback.mk' (by simpa only [Category.assoc] using sq.w)
  · intro Z g h eq₁ eq₂
    exact sq.hom_ext eq₁ (by simpa only [← Category.assoc] using congrArg (· ≫ j) eq₂)
  · intro Z g h fac
    have fac' : g ≫ s = (h ≫ j) ≫ f := by simpa only [Category.assoc] using fac
    let t := sq.lift g (h ≫ j) fac'
    refine ⟨t,sq.lift_fst ..,(cancel_mono j).mp ?_⟩
    simpa only [Category.assoc] using sq.lift_snd g (h ≫ j) fac'

/-- A finite list of functions, depending only on the presentation and its
étale open, works at all integral specializations whose generic point avoids
the image of its complement. The conclusion applies to the full pullback. -/
theorem genericallyEtale_genericTests [IsNoetherian X] (f : X ⟶ Spec (.of R))
    [LocallyOfFinitePresentation f] [QuasiCompact f] (U : X.Opens) [Etale (U.ι ≫ f)] :
    ∃ tests : Finset R, ∀ (Q : Type) [CommRing Q] [IsDomain Q] (θ : R →+* Q),
      (∀ x, f x = comap θ ⟨⊥,Ideal.isPrime_bot⟩ → x ∈ U) →
      ∃ r ∈ tests, θ r ≠ 0 ∧ ∀ {V T : Scheme.{0}} [IsReduced V] (s : V ⟶ Spec (.of Q))
        (v : T ⟶ V) (a : T ⟶ X), (∀ x, θ r ∉ (s x).asIdeal) →
        IsPullback v a (s ≫ Spec.map (CommRingCat.ofHom θ)) f → IsFinite v ∧ Etale v := by
  classical
  let bad := f '' (U : Set X)ᶜ
  have hc : IsConstructible bad := f.isConstructible_image
    (((TopologicalSpace.NoetherianSpace.isCompact (U : Set X)).isRetrocompact U.isOpen).isConstructible U.isOpen).compl
  obtain ⟨t,ht⟩ := exists_constructibleSetData_iff.mpr hc.compl
  let : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (U : Set X))
  let : QuasiSeparatedSpace U.toScheme := IsLocallyNoetherian.quasiSeparatedSpace
  obtain ⟨et,on⟩ := etalePresentation_genericTests (U.ι ≫ f)
  refine ⟨t.biUnion (fun c ↦ et.image (· * c.f)),fun Q _ _ θ generic ↦ ?_⟩
  let η : PrimeSpectrum Q := ⟨⊥,Ideal.isPrime_bot⟩
  have gen : comap θ η ∈ badᶜ := fun ⟨x,hx,h⟩ ↦ hx (generic x h)
  rw [← ht] at gen
  obtain ⟨c,hc,onC⟩ := Set.mem_iUnion₂.mp gen
  have nz : θ c.f ≠ 0 := fun ze ↦ onC.2 (Set.singleton_subset_iff.mpr ze)
  obtain ⟨r,mem,nr,etale⟩ := on Q θ
  refine ⟨r*c.f,Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_image_of_mem _ mem⟩,by rw [map_mul]; exact mul_ne_zero nr nz,?_⟩
  intro V T _ s v a inside sq
  have cut (y : V) : θ r ∉ (s y).asIdeal ∧ θ c.f ∉ (s y).asIdeal := by
    have h := inside y
    rw [map_mul] at h
    exact ⟨fun hr ↦ h (Ideal.mul_mem_right _ _ hr),fun hc ↦ h (Ideal.mul_mem_left _ _ hc)⟩
  have outside (y : V) : comap θ (s y) ∉ bad := by
    change comap θ (s y) ∈ badᶜ
    rw [← ht]
    refine Set.mem_iUnion₂.mpr ⟨c,hc,fun z hz ↦ ?_,fun hh ↦ (cut y).2 (hh (Set.mem_singleton _))⟩
    have ze : θ z = 0 := onC.1 hz
    change θ z ∈ (s y).asIdeal
    simpa only [ze] using (s y).asIdeal.zero_mem
  have sub : Set.range a ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    by_contra hx
    exact outside (v x) ⟨a x,hx,(congrArg (fun g : T ⟶ Spec (.of R) ↦ g x) sq.w).symm⟩
  let a' := IsOpenImmersion.lift U.ι a sub
  have eq : a' ≫ U.ι = a := IsOpenImmersion.lift_fac _ _ _
  have hsq := restrictSource U.ι v a' (s ≫ Spec.map (CommRingCat.ofHom θ)) f (eq.symm ▸ sq)
  have fin := etale s (fun y ↦ (cut y).1)
  refine ⟨?_,MorphismProperty.of_isPullback hsq.flip (inferInstanceAs (Etale (U.ι ≫ f)))⟩
  rw [← hsq.isoPullback_hom_fst]
  infer_instance

/-- For a fixed finite-type presentation with a chosen étale open, a
component whose generic fibre is wholly contained in that open has a
bounded principal chart on which the entire original family is finite étale.
Its cut is uniform across specializations and residue characteristics. -/
theorem genericallyEtale_affineCut [IsNoetherian X] (f : X ⟶ Spec (.of R))
    [LocallyOfFinitePresentation f] [QuasiCompact f] (U : X.Opens) [Etale (U.ι ≫ f)]
    {m : ℕ} (gen : Fin m → R) (surj : Function.Surjective (aeval (R:=ℤ) gen)) (b : ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (p : ℕ) (I : Ideal (Poly K p)) [I.IsPrime]
      (θ : R →+* (Poly K p ⧸ I)) (z : Fin m → Poly K p),
      (∀ j, Ideal.Quotient.mk I (z j) = θ (gen j)) → (∀ j, (z j).totalDegree ≤ b) →
      (∀ x, f x = comap θ ⟨⊥,Ideal.isPrime_bot⟩ → x ∈ U) →
      ∃ D : Poly K p, D ∉ I ∧ D.totalDegree ≤ N ∧ ∀ {T : Scheme.{0}}
        (v : T ⟶ Spec (.of (Localization.Away (Ideal.Quotient.mk I D)))) (a : T ⟶ X),
        IsPullback v a (etaleComponentMap I θ D) f → IsFinite v ∧ Etale v := by
  classical
  obtain ⟨tests,on⟩ := genericallyEtale_genericTests f U
  let g (r : R) := (surj r).choose
  refine ⟨tests.sup (fun r ↦ (g r).totalDegree*b),fun K _ p I _ θ z lifts cap generic ↦ ?_⟩
  obtain ⟨r,mem,nr,finite⟩ := on _ θ generic
  have eq : (Ideal.Quotient.mk I).comp (aeval (R:=ℤ) z).toRingHom = θ.comp (aeval (R:=ℤ) gen).toRingHom := by
    ext j
    · simp
    · simpa using lifts j
  let D := aeval z (g r)
  have val : Ideal.Quotient.mk I D = θ r := (DFunLike.congr_fun eq (g r)).trans (congrArg θ (surj r).choose_spec)
  have nz : D ∉ I := fun h ↦ nr (val.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  let Q := Poly K p ⧸ I
  let S := Localization.Away (Ideal.Quotient.mk I D)
  let : IsDomain S := Localization.Away.isDomain (fun h ↦ nz (Ideal.Quotient.eq_zero_iff_mem.mp h))
  refine ⟨D,nz,(totalDegree_aeval_le (D:=b) (f:=z) (g r) (fun j _ ↦ cap j)).trans
    (Finset.le_sup (f:=fun r ↦ (g r).totalDegree*b) mem),?_⟩
  intro T v a square
  apply finite (Spec.algebraMap Q S) v a _ square
  intro x
  rw [← val]
  exact x.asIdeal.notMem_of_isUnit (IsLocalization.Away.algebraMap_isUnit (S:=S) _)

end DimensionGrowth.Fourier
