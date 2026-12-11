/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Geometry
import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ConstructibleReduction
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.FiniteEtaleStratification
import Mathlib.Topology.Spectral.ConstructibleTopology
import TauCeti.Algebra.MvPolynomial.Degrees

/-! A fixed étale presentation admits uniformly bounded finite étale charts on
all specialized irreducible components. The defining relations of the base
may hold only modulo the component ideal. The cut is chosen before choosing
any coefficient sheaf on the specialized source. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial PrimeSpectrum Topology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R]

/-- Finitely many nonvanishing tests on the fixed affine base suffice for
all maps into domains and for every constructible covering, including a
cover initially given with an infinite index type. -/
theorem constructibleCover_genericTests {ι : Type*} (S : ι → Set (PrimeSpectrum R))
    (hc : ∀ i, IsConstructible (S i)) (cover : ∀ x, ∃ i, x ∈ S i) :
    ∃ tests : Finset R, ∀ (Q : Type) [CommRing Q] [IsDomain Q] (θ : R →+* Q),
      ∃ i, ∃ r ∈ tests, θ r ≠ 0 ∧ ∀ x : PrimeSpectrum Q, θ r ∉ x.asIdeal → comap θ x ∈ S i := by
  classical
  let O (i : ι) : Set (WithConstructibleTopology (PrimeSpectrum R)) := WithTopology.ofTopology ⁻¹' S i
  have ho (i : ι) : IsOpen (O i) := by
    apply WithConstructibleTopology.isOpen_iff.mpr
    change @IsOpen _ (constructibleTopology (PrimeSpectrum R)) (S i)
    rw [constructibleTopology_eq_generateFrom_isConstructible]
    exact TopologicalSpace.isOpen_generateFrom_of_mem (hc i)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O ho (fun x _ ↦ Set.mem_iUnion.mpr (cover (WithTopology.ofTopology x)))
  choose data repr using fun i ↦ exists_constructibleSetData_iff.mpr (hc i)
  refine ⟨t.biUnion (fun i ↦ (data i).image BasicConstructibleSetData.f),fun Q _ _ θ ↦ ?_⟩
  let η : PrimeSpectrum Q := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨i, mem, hi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ
    (WithTopology.toTopology (constructibleTopology (PrimeSpectrum R)) (comap θ η))))
  change comap θ η ∈ S i at hi
  rw [← repr i] at hi
  obtain ⟨c, h, good⟩ := Set.mem_iUnion₂.mp hi
  refine ⟨i, c.f, Finset.mem_biUnion.mpr ⟨i,mem,Finset.mem_image_of_mem _ h⟩,
    fun die ↦ good.2 (Set.singleton_subset_iff.mpr die),fun x nz ↦ ?_⟩
  rw [← repr i]
  refine Set.mem_iUnion₂.mpr ⟨c,h,fun a ha ↦ ?_,fun bad ↦ nz (bad (Set.mem_singleton _))⟩
  have ze : θ a = 0 := good.1 ha
  change θ a ∈ x.asIdeal
  simpa only [ze] using x.asIdeal.zero_mem

/-- For a quasi-compact quasi-separated étale scheme over an affine base,
one of finitely many base functions gives a principal finite étale chart
after specialization to any integral domain. -/
theorem etalePresentation_genericTests {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of R)) [Etale f] :
    ∃ tests : Finset R, ∀ (Q : Type) [CommRing Q] [IsDomain Q] (θ : R →+* Q),
      ∃ r ∈ tests, θ r ≠ 0 ∧ ∀ {V : Scheme.{0}} [IsReduced V] (s : V ⟶ Spec (.of Q)),
        (∀ x, θ r ∉ (s x).asIdeal) → IsFinite (pullback.fst (s ≫ Spec.map (CommRingCat.ofHom θ)) f) := by
  classical
  obtain ⟨P, part, hc, finite⟩ := exists_constructible_partition_finite_etale f
  let S (i : P) : Set (PrimeSpectrum R) := i.val
  obtain ⟨tests, on⟩ := constructibleCover_genericTests S (fun i ↦ hc i.val i.property) (fun x ↦ by
    obtain ⟨s,⟨hs,hx⟩,_⟩ := part.1.2 x
    exact ⟨⟨s,hs⟩,hx⟩)
  refine ⟨tests,fun Q _ _ θ ↦ ?_⟩
  obtain ⟨i,r,hr,nz,good⟩ := on Q θ
  obtain ⟨Y,j,hj,image,fin,_⟩ := finite i.val i.property
  refine ⟨r,hr,nz,?_⟩
  intro V _ s inside
  obtain ⟨v,fac⟩ := Scheme.exists_comp_eq_of_isImmersion_of_isReduced j (s ≫ Spec.map (CommRingCat.ofHom θ)) (by
    rw [image]
    rintro _ ⟨x,rfl⟩
    exact good _ (inside x))
  rw [← fac]
  let q := pullback.fst v (pullback.fst j f)
  let a := pullback.snd v (pullback.fst j f) ≫ pullback.snd j f
  have sq : IsPullback q a (v ≫ j) f :=
    (IsPullback.of_hasPullback v (pullback.fst j f)).paste_vert (IsPullback.of_hasPullback j f)
  rw [← sq.isoPullback_inv_fst]
  infer_instance

/-- A polynomial representative of the nonvanishing test is computed from
the fixed generators. Its degree is uniform in the geometric field,
component ideal, and specialization. The source may be nonfinite before
restriction to this cut. -/
theorem etalePresentation_componentCut {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of R)) [Etale f] {m : ℕ} (gens : Fin m → R)
    (generates : Function.Surjective (aeval (R := ℤ) gens)) (b : ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (p : ℕ) (I : Ideal (Poly K p)) [I.IsPrime]
      (θ : R →+* (Poly K p ⧸ I)) (z : Fin m → Poly K p),
      (∀ j, Ideal.Quotient.mk I (z j) = θ (gens j)) → (∀ j, (z j).totalDegree ≤ b) →
      ∃ D : Poly K p, D ∉ I ∧ D.totalDegree ≤ N ∧
        ∀ {V : Scheme.{0}} [IsReduced V] (s : V ⟶ Spec (.of (Poly K p ⧸ I))),
          (∀ x, Ideal.Quotient.mk I D ∉ (s x).asIdeal) →
          IsFinite (pullback.fst (s ≫ Spec.map (CommRingCat.ofHom θ)) f) := by
  classical
  obtain ⟨tests,on⟩ := etalePresentation_genericTests f
  let g (r : R) := (generates r).choose
  refine ⟨tests.sup (fun r ↦ (g r).totalDegree*b),fun K _ p I _ θ z lifts degree ↦ ?_⟩
  have eq : (Ideal.Quotient.mk I).comp (aeval (R:=ℤ) z).toRingHom = θ.comp (aeval (R:=ℤ) gens).toRingHom := by
    ext j
    · simp
    · simpa using lifts j
  obtain ⟨r,mem,nz,finite⟩ := on _ θ
  let D := aeval z (g r)
  have val : Ideal.Quotient.mk I D = θ r := (DFunLike.congr_fun eq (g r)).trans (congrArg θ (generates r).choose_spec)
  refine ⟨D,fun h ↦ nz (val.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h)),
    (totalDegree_aeval_le (D := b) (f := z) (g r) (fun j _ ↦ degree j)).trans (Finset.le_sup (f:=fun r ↦ (g r).totalDegree*b) mem),?_⟩
  intro V _ s good
  exact finite s (by simpa only [val] using good)

/-- The actual morphism of the principal chart over the component. -/
abbrev etaleComponentMap {K : Type} [Field K] {p : ℕ} (I : Ideal (Poly K p))
    (θ : R →+* (Poly K p ⧸ I)) (D : Poly K p) :=
  Spec.algebraMap (Poly K p ⧸ I) (Localization.Away (Ideal.Quotient.mk I D)) ≫ Spec.map (CommRingCat.ofHom θ)

/-- Any scheme presentation of the cartesian family on the selected
principal open has finite étale projection; the bound is fixed before
choosing the field and the component. -/
theorem etalePresentation_affineCut {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of R)) [Etale f] {m : ℕ} (gens : Fin m → R)
    (generates : Function.Surjective (aeval (R := ℤ) gens)) (b : ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (p : ℕ) (I : Ideal (Poly K p)) [I.IsPrime]
      (θ : R →+* (Poly K p ⧸ I)) (z : Fin m → Poly K p),
      (∀ j, Ideal.Quotient.mk I (z j) = θ (gens j)) → (∀ j, (z j).totalDegree ≤ b) →
      ∃ D : Poly K p, D ∉ I ∧ D.totalDegree ≤ N ∧ ∀ {T : Scheme.{0}}
        (v : T ⟶ Spec (.of (Localization.Away (Ideal.Quotient.mk I D)))) (a : T ⟶ X),
        IsPullback v a (etaleComponentMap I θ D) f → IsFinite v ∧ Etale v := by
  obtain ⟨N,on⟩ := etalePresentation_componentCut f gens generates b
  refine ⟨N,fun K _ p I _ θ z lifts cap ↦ ?_⟩
  obtain ⟨D,nz,deg,fin⟩ := on K p I θ z lifts cap
  let Q := Poly K p ⧸ I
  let S := Localization.Away (Ideal.Quotient.mk I D)
  let : IsDomain S := Localization.Away.isDomain (fun h ↦ nz (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have good : IsFinite (pullback.fst (etaleComponentMap I θ D) f) := fin (Spec.algebraMap Q S)
    (fun x ↦ x.asIdeal.notMem_of_isUnit (IsLocalization.Away.algebraMap_isUnit (S:=S) _))
  refine ⟨D,nz,deg,?_⟩
  intro T v a sq
  refine ⟨?_,MorphismProperty.of_isPullback sq.flip (inferInstanceAs (Etale f))⟩
  rw [← sq.isoPullback_hom_fst]
  infer_instance

end DimensionGrowth.Fourier
