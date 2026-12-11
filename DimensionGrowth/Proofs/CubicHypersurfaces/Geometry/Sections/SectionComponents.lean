/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
/-
The normalization and contraction argument is adapted from the Tau Ceti
contributors' RingTheory/KrullDimension/{Integral,FiniteType} (2026, Apache 2.0).
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.HypersurfaceSection
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization

/-! Purity and the total degree of a proper hypersurface section. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- Deleting a variable occurring in f leaves independent coordinates
modulo (f). This computes the dimension even for inhomogeneous f. -/
theorem affineHypersurface_dimension {k : Type*} [Field k] {n : ℕ} (f : Poly k n)
    (hf : f ≠ 0) (hu : ¬ IsUnit f) :
    ringKrullDim (Poly k n ⧸ Ideal.span {f}) + 1 = ringKrullDim (Poly k n) := by
  classical
  have vars : f.vars.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h ↦ hu (by
    have eq := vars_eq_empty_iff_eq_C.mp h
    have nz : f.coeff 0 ≠ 0 := fun hz ↦ hf (by rw [eq,hz,map_zero])
    exact eq ▸ (nz.isUnit.map C))
  obtain ⟨j,hj⟩ := vars
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    let q := Ideal.Quotient.mkₐ k (Ideal.span {f})
    let a := j.succAbove
    have ind : AlgebraicIndependent k (fun i ↦ q (X (a i))) := by
      apply algebraicIndependent_iff.mpr
      intro p hp
      by_contra hn
      have comp : q.comp (rename a) = aeval (fun i ↦ q (X (a i))) := by ext; simp
      have mem : rename a p ∈ Ideal.span {f} :=
        Ideal.Quotient.eq_zero_iff_mem.mp ((DFunLike.congr_fun comp p).trans hp)
      obtain ⟨g,hg⟩ := Ideal.mem_span_singleton.mp mem
      have inj : Function.Injective (rename a : Poly k n →ₐ[k] Poly k (n+1)) :=
        rename_injective a Fin.succAbove_right_injective
      have hnon : rename a p ≠ 0 := (map_ne_zero_iff _ inj).mpr hn
      have ng : g ≠ 0 := fun h ↦ hnon (by rw [hg,h,mul_zero])
      have deg : (rename a p).degreeOf j = 0 := by
        by_contra hn'
        obtain ⟨i,_,he⟩ := mem_vars_rename a p (mem_vars_iff_degreeOf_ne_zero.mpr hn')
        exact j.succAbove_ne i he
      rw [hg, degreeOf_mul_eq hf ng] at deg
      exact (mem_vars_iff_degreeOf_ne_zero.mp hj) (Nat.eq_zero_of_add_eq_zero_right deg)
    have lower := independent_coordinates_le_dimension ind
    have upper := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf)
    apply upper.antisymm
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_fin, Nat.cast_succ]
    exact add_le_add_left lower 1

/-- A height-one prime in any finite type coordinate domain over a field
has quotient dimension exactly one less. -/
theorem heightOne_quotient_dimension (k : Type*) [Field k] {A : Type*} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (P : Ideal A) [P.IsPrime] (hp : P.height = 1) :
    ringKrullDim (A ⧸ P) + 1 = ringKrullDim A := by
  obtain ⟨s,g,hg,hi⟩ := exists_integral_inj_algHom_of_fg k A
  algebraize [g.toRingHom]
  let R := Poly k s
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hg
  let Q := P.under R
  have heights := Order.height_eq_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
    (fun a b h ↦ Ideal.IsIntegral.under_lt_under h) (fun a b hb ↦ by
      have : a.asIdeal.LiesOver (PrimeSpectrum.comap (algebraMap R A) a).asIdeal := ⟨rfl⟩
      obtain ⟨U,lt,hU,under⟩ := Ideal.exists_ideal_lt_liesOver_of_lt (p := b.asIdeal) a.asIdeal hb
      exact ⟨⟨U,hU⟩,lt,PrimeSpectrum.ext under.over.symm⟩) (⟨P,inferInstance⟩ : PrimeSpectrum A)
  rw [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at heights
  have hQ : Q.height = 1 := heights.symm.trans hp
  obtain ⟨f,eq⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hQ
  have nf : f ≠ 0 := fun hz ↦ Q.ne_bot_of_height_eq_one hQ (by simpa [hz] using eq)
  have primeQ : Q.IsPrime := inferInstance
  have nu : ¬ IsUnit f := fun hu ↦ primeQ.ne_top (eq.trans
    (Ideal.span_singleton_eq_top.mpr hu))
  let : FaithfulSMul (R ⧸ Q) (A ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Ideal.algebraMap_quotient_injective
  rw [dimension_eq_of_integral_extension (R := R) (A := A),
    dimension_eq_of_integral_extension (R := R ⧸ Q) (A := A ⧸ P), eq]
  exact affineHypersurface_dimension f nf nu

/-- All minimal primes of the proper cut have the same affine dimension,
before passing to the reduced subscheme or discarding the origin. -/
theorem section_minimalPrime_dimension {k : Type*} [Field k] {n : ℕ}
    (I : Ideal (Poly k n)) [I.IsPrime] {F : Poly k n} (hn : F ∉ I)
    (P : Ideal (Poly k n)) (hp : P ∈ (I ⊔ Ideal.span {F}).minimalPrimes) :
    ringKrullDim (Poly k n ⧸ P) + 1 = ringKrullDim (Poly k n ⧸ I) := by
  let A := Poly k n ⧸ I
  let q := Ideal.Quotient.mk I
  let p := P.map q
  have hle : I ≤ P := (show I ≤ I ⊔ Ideal.span {F} from le_sup_left).trans hp.le
  have : P.IsPrime := hp.isPrime
  have : p.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hle
  have min : p ∈ (Ideal.span {q F}).minimalPrimes := by
    have h := Ideal.minimalPrimes_map_of_surjective (f := q) Ideal.Quotient.mk_surjective (Ideal.span {F})
    rw [Ideal.map_span, Set.image_singleton, show RingHom.ker q = I from Ideal.mk_ker,
      sup_comm (Ideal.span {F}) I] at h
    exact h ▸ Set.mem_image_of_mem _ hp
  have nz : q F ≠ 0 := fun h ↦ hn (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have ne : p ≠ ⊥ := fun h ↦ nz (Ideal.mem_bot.mp (h ▸ min.le (Ideal.mem_span_singleton_self _)))
  have height : p.height = 1 := (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p min).antisymm
    (Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp ne))
  rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hle)]
  exact heightOne_quotient_dimension k p height

attribute [local instance] MvPolynomial.gradedAlgebra

/-- All reduced projective components of one proper cut, with their
dimensions, combined degree and an exact cover away from the cone vertex.
For a zero-dimensional input the list is empty. -/
theorem properSection_components {k : Type*} [Field k] {n d δ r : ℕ}
    (I : Ideal (Poly k n)) (hI : IsProjectiveIdeal I) (degree : DimDegree I d δ)
    {F : Poly k n} (hf : F.IsHomogeneous r) (hn : F ∉ I) (hr : 0 < r) :
    let J := I ⊔ Ideal.span {F}
    ∃ pieces : List (Ideal (Poly k n) × ℕ × ℕ),
      (pieces.map (fun t ↦ t.2.2)).sum ≤ r*δ ∧
      (∀ t ∈ pieces, t.1 ∈ J.minimalPrimes ∧ IsProjectiveIdeal t.1 ∧ t.2.1+1 = d ∧
        0 < t.2.2 ∧ DimDegree t.1 t.2.1 t.2.2) ∧
      ∀ x : Vec k n, x ≠ 0 → (x ∈ zeroLocus k J ↔ ∃ t ∈ pieces, x ∈ zeroLocus k t.1) := by
  classical
  let : I.IsPrime := hI.2.1
  let J := I ⊔ Ideal.span {F}
  let T := {P : Ideal (Poly k n) | P ∈ J.minimalPrimes ∧ ∃ i : Fin n, X i ∉ P}
  let : Finite T := ((J.finite_minimalPrimes_of_isNoetherianRing _).subset (fun _ h ↦ h.1 : T ⊆ _)).to_subtype
  let := Fintype.ofFinite T
  have homI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k) := fun t g hg ↦ by
    change ((DirectSum.decompose (homogeneousSubmodule (Fin n) k) g t : _) : Poly k n) ∈ I
    rw [show ((DirectSum.decompose (homogeneousSubmodule (Fin n) k) g t : _) : Poly k n) =
      homogeneousComponent t g from decomposition.decompose'_apply g t]
    exact hI.1 g hg t
  have homJ := homI.sup (Ideal.homogeneous_span (homogeneousSubmodule (Fin n) k) {F}
    (by rintro _ rfl; exact ⟨r,hf⟩))
  have projective (p : T) : IsProjectiveIdeal p.val := by
    have hom := homogeneous_minimal_prime homJ p.property.1
    exact ⟨fun _ hg t ↦ homogeneousComponent_mem_of_mem hom hg t,p.property.1.isPrime,p.property.2⟩
  choose dim e pos deg using fun p : T ↦ projectiveIdeal_has_dimDegree p.val (projective p)
  have dims (p : T) : dim p + 1 = d := by
    have h := section_minimalPrime_dimension I hn p.val p.property.1
    rw [coneDimension_of_dimDegree _ (projective p) (deg p), coneDimension_of_dimDegree _ hI degree] at h
    have eq : dim p+1+1 = d+1 := by exact_mod_cast h
    omega
  have budget : ∑ p, e p ≤ r*δ := by
    cases d with
    | zero =>
      have : IsEmpty T := ⟨fun p ↦ (Nat.succ_ne_zero _) (dims p)⟩
      simp
    | succ d =>
      apply section_componentDegree_bound I hI degree hf hn hr (fun p : T ↦ p.val)
        (fun p ↦ p.property.1.le) projective _ e
      · intro p
        simpa [Nat.succ.inj (dims p)] using deg p
      · intro p q ne le
        exact ne (Subtype.ext (le.antisymm (q.property.1.2 p.property.1.1 le)))
  let entry (p : T) : Ideal (Poly k n) × ℕ × ℕ := (p.val, dim p, e p)
  let pieces := Finset.univ.toList.map entry
  have entries (t) : t ∈ pieces ↔ ∃ p : T, entry p = t := by simp [pieces]
  refine ⟨pieces,?_,?_,?_⟩
  · simpa only [pieces, List.map_map, Finset.sum_map_toList, entry, Function.comp_def] using budget
  · intro t ht
    obtain ⟨p,rfl⟩ := (entries t).mp ht
    exact ⟨p.property.1,projective p,dims p,pos p,deg p⟩
  · intro x nx
    constructor
    · intro hx
      let m := vanishingIdeal k {x}
      have le : J ≤ m := fun g hg ↦ (mem_vanishingIdeal_singleton_iff x g).mpr (hx g hg)
      obtain ⟨p,hp,pm⟩ := Ideal.exists_minimalPrimes_le le
      obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra! h; exact nx (funext h)
      have surv : X i ∉ p := fun h ↦ hi (by simpa using (mem_vanishingIdeal_singleton_iff x _).mp (pm h))
      let u : T := ⟨p,hp,i,surv⟩
      exact ⟨entry u,(entries _).mpr ⟨u,rfl⟩,fun g hg ↦ (mem_vanishingIdeal_singleton_iff x g).mp (pm hg)⟩
    · rintro ⟨t,ht,hx⟩
      obtain ⟨p,rfl⟩ := (entries t).mp ht
      exact fun g hg ↦ hx g (p.property.1.le hg)

end DimensionGrowth
