/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierComponentAmbientOpen
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseProjectionBoundary

/-! The simultaneous marked charts as principal open subschemes of the
original reduced closure, with a single ideal defining the closed boundary. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth

/-- The reduced scheme cut out by a family of equations inside an affine
quotient has as its image exactly the closed complement of the principal
opens, on all scheme points. -/
theorem phaseBoundary_reducedClosedImmersion {A ι : Type} [CommRing A] (I : Ideal A) (a : ι → A) :
    let D := I ⊔ Ideal.span (Set.range a)
    let f := Ideal.Quotient.factor (show I ≤ D.radical from le_sup_left.trans Ideal.le_radical)
    IsClosedImmersion (Spec.map (CommRingCat.ofHom f)) ∧
      Set.range (PrimeSpectrum.comap f) =
        (⋃ i, (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I (a i)) : Set (PrimeSpectrum (A ⧸ I))))ᶜ := by
  intro D f
  have incl : I ≤ D.radical := le_sup_left.trans Ideal.le_radical
  have onto : Function.Surjective f := Ideal.Quotient.factor_surjective incl
  refine ⟨IsClosedImmersion.spec_of_surjective _ onto,?_⟩
  rw [range_comap_of_surjective _ _ onto]
  ext x
  let J := x.asIdeal.comap (Ideal.Quotient.mk I)
  have prime : J.IsPrime := x.isPrime.comap _
  have below : I ≤ J := by
    intro v hv
    change Ideal.Quotient.mk I v ∈ x.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hv]
    exact x.asIdeal.zero_mem
  change RingHom.ker f ≤ x.asIdeal ↔ _
  have lift : RingHom.ker f ≤ x.asIdeal ↔ D.radical ≤ J := by
    refine ⟨fun h v hv ↦ h (show Ideal.Quotient.mk I v ∈ RingHom.ker f from Ideal.Quotient.eq_zero_iff_mem.mpr hv),?_⟩
    intro h v hv
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective v
    exact h (Ideal.Quotient.eq_zero_iff_mem.mp hv)
  rw [lift,prime.isRadical.radical_le_iff,show D = I ⊔ Ideal.span (Set.range a) from rfl,sup_le_iff,
    and_iff_right below,Ideal.span_le]
  simp only [Set.mem_compl_iff,Set.mem_iUnion,not_exists]
  change Set.range a ⊆ (J : Set A) ↔ ∀ i, ¬¬ (a i ∈ J)
  simp only [not_not,Set.range_subset_iff]
  rfl

/-- Equations for the closed complement of all marked chart immersions.
Its reduced coordinate ring has dimension strictly below the fibre dimension. -/
def FourierPhaseSchemeBoundary {k : Type} [Field k] [Fintype k] {n e : ℕ}
    (S : Set (Vec (Alg k) n)) (dim : affineDim S = ↑(e+1))
    (y : {C | topComponent S C (e+1)} → Fin (e+1) → Poly (Alg k) n)
    (g : {C | topComponent S C (e+1)} → Poly (Alg k) (e+1)) : Prop :=
    let K := Alg k
    let I := vanishingIdeal K S
    let U := fun C : {C | topComponent S C (e+1)} ↦ {x ∈ C.val | eval x (aeval (y C) (g C)) ≠ 0}
    ∃ a : {C | topComponent S C (e+1)} → Poly K n,
      (∀ C, let J := vanishingIdeal K C.val
        let q := Ideal.Quotient.mkₐ K J
        let w := aeval (R := K) (q ∘ y C) (g C)
        let v := Spec.algebraMap (Poly K n ⧸ J) (Localization.Away w) ≫
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (topComponent_minimalPrime dim C.property).le))
        IsOpenImmersion v ∧ Set.range v =
          (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I (a C)) : Set (PrimeSpectrum (Poly K n ⧸ I)))) ∧
      let D := I ⊔ Ideal.span (Set.range a)
      zeroLocus K D = zeroLocus K I \ ⋃ C, U C ∧ ringKrullDim (Poly K n ⧸ D.radical) ≤ e

theorem fourierPhaseCharts_closedBoundary {k : Type} [Field k] [Fintype k] {n e N : ℕ}
    {S : Set (Vec (Alg k) n)} {P : Poly (Alg k) n} (dim : affineDim S = ↑(e+1))
    (y : {C | topComponent S C (e+1)} → Fin (e+1) → Poly (Alg k) n)
    (t : {C | topComponent S C (e+1)} → Fin (e+1))
    (g : {C | topComponent S C (e+1)} → Poly (Alg k) (e+1))
    (charts : ∀ C, FourierPhaseProjectionChartData S C.val P (e+1) N C.property.2.1 (y C) (t C) (g C)) :
    FourierPhaseSchemeBoundary S dim y g := by
  unfold FourierPhaseSchemeBoundary
  intro K I U
  let Z := {C | topComponent S C (e+1)}
  choose m a power other opn image using fun C : Z ↦ (charts C).ambientPrincipal dim C.property
  refine ⟨a,fun C ↦ ⟨opn C,image C⟩,?_⟩
  intro D
  have coeff (C : Z) (x : Vec K n) (hx : x ∈ C.val) :
      eval x (a C) = (eval x (aeval (y C) (g C)))^(m C+1) := by
    let J := vanishingIdeal K C.val
    let q := Ideal.Quotient.mkₐ K J
    let c := aeval (y C) (g C)
    have comp : q.comp (aeval (y C)) = aeval (q ∘ y C) := by ext i; simp
    have diff : a C - c^(m C+1) ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change q (a C - c^(m C+1)) = 0
      rw [map_sub,map_pow,sub_eq_zero,show q c = _ from DFunLike.congr_fun comp (g C)]
      exact power C)
    have val := diff x hx
    change eval x (a C - c^(m C+1)) = 0 at val
    change eval x (a C) = (eval x c)^(m C+1)
    simpa only [map_sub,map_pow,sub_eq_zero] using val
  have locus : zeroLocus K D = zeroLocus K I \ ⋃ C, U C := by
    ext x
    have eq : x ∈ zeroLocus K D ↔ x ∈ zeroLocus K I ∧ ∀ C : Z, eval x (a C) = 0 := by
      let Jx := vanishingIdeal K ({x} : Set (Vec K n))
      have atPoint (L : Ideal (Poly K n)) : x ∈ zeroLocus K L ↔ L ≤ Jx :=
        ⟨fun h v hv ↦ (mem_vanishingIdeal_singleton_iff x v).mpr (h v hv),
         fun h v hv ↦ (mem_vanishingIdeal_singleton_iff x v).mp (h hv)⟩
      rw [atPoint,atPoint,show D = I ⊔ Ideal.span (Set.range a) from rfl,sup_le_iff,Ideal.span_le]
      exact and_congr_right fun _ ↦ ⟨fun h C ↦ (mem_vanishingIdeal_singleton_iff x _).mp (h ⟨C,rfl⟩),
        fun h _ ⟨C,eq⟩ ↦ eq ▸ (mem_vanishingIdeal_singleton_iff x _).mpr (h C)⟩
    rw [eq]
    constructor
    · rintro ⟨hx,van⟩
      refine ⟨hx,?_⟩
      intro inside
      obtain ⟨C,hC,nz⟩ := Set.mem_iUnion.mp inside
      exact (pow_ne_zero _ nz) ((coeff C x hC).symm.trans (van C))
    · rintro ⟨hx,off⟩
      refine ⟨hx,fun C ↦ ?_⟩
      by_cases mem : x ∈ C.val
      · rw [coeff C x mem,show eval x (aeval (y C) (g C)) = 0 from
            of_not_not fun nz ↦ off (Set.mem_iUnion.mpr ⟨C,mem,nz⟩),zero_pow (by omega)]
      · obtain ⟨Q,minQ,below⟩ := Ideal.exists_minimalPrimes_le
          (show I ≤ vanishingIdeal K ({x} : Set (Vec K n)) from fun v hv ↦
            (mem_vanishingIdeal_singleton_iff x v).mpr (hx v hv))
        have atQ : x ∈ zeroLocus K Q := fun v hv ↦ (mem_vanishingIdeal_singleton_iff x v).mp (below hv)
        have ne : Q ≠ vanishingIdeal K C.val := fun eq ↦ mem (C.property.1 ▸ (eq ▸ atQ))
        exact atQ _ (other C Q minQ ne)
  refine ⟨locus,?_⟩
  have bound := affineDim_le_of_dimAtMost (fourierPhaseProjectionChart_boundary dim y t g charts).2.2
  rw [← locus] at bound
  change ringKrullDim (Poly K n ⧸ vanishingIdeal K (zeroLocus K D)) ≤ _ at bound
  rwa [vanishingIdeal_zeroLocus_eq_radical] at bound

end DimensionGrowth
