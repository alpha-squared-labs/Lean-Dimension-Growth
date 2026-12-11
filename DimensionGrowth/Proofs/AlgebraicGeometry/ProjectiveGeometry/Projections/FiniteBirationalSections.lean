/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionComponents
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! Pulling a section back along a finite birational projection. A section of
expected dimension cannot acquire an extra component in the conductor locus.
The ideals of the sections may have nilpotents. -/

public noncomputable section
namespace DimensionGrowth

section FiniteProjection

variable {B R : Type*} [CommRing B] [CommRing R] [IsDomain R] [Algebra B R]
  [FaithfulSMul B R] [Algebra.IsIntegral B R]

/-- For a finite birational projection with conductor `c`, a prime reduced
section lifts to a prime reduced section if no upstairs component is contained
in the conductor. The denominator works for all coordinates simultaneously. -/
theorem finiteBirationalSection_prime_of_conductor (J : Ideal B) (prime : J.radical.IsPrime)
    (c : B) (den : ∀ x : R, ∃ a : B, algebraMap B R a = algebraMap B R c * x)
    (away : ∀ Q ∈ (J.map (algebraMap B R)).minimalPrimes, algebraMap B R c ∉ Q) :
    (J.map (algebraMap B R)).radical.IsPrime := by
  let _ : J.radical.IsPrime := prime
  obtain ⟨P,hP,over⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := R) J.radical (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective B R)]
    exact bot_le)
  let K := J.map (algebraMap B R)
  have sub : K ≤ P := Ideal.map_le_iff_le_comap.mpr (J.le_radical.trans over.ge)
  have lower : P ≤ K.radical := by
    rw [← Ideal.sInf_minimalPrimes]
    apply le_sInf
    intro Q hQ x hx
    obtain ⟨a,ha⟩ := den x
    have ina : a ∈ J.radical := over ▸ (show algebraMap B R a ∈ P by rw [ha]; exact P.mul_mem_left _ hx)
    have into : J.radical ≤ Q.comap (algebraMap B R) :=
      (hQ.isPrime.comap _).radical_le_iff.mpr (Ideal.map_le_iff_le_comap.mp hQ.le)
    exact (hQ.isPrime.mem_or_mem (ha ▸ into ina)).resolve_left (away Q hQ)
  exact ((hP.radical_le_iff.mpr sub).antisymm lower).symm ▸ hP

omit [IsDomain R] [FaithfulSMul B R] in
/-- A finite projection preserves the dimension of each irreducible
component under contraction. If a component over a `d`-dimensional prime
has dimension at least `d`, it dominates the whole target section. -/
theorem integralSection_contraction_of_dimension {J : Ideal B} (prime : J.IsPrime) (d : ℕ)
    (dimension : ringKrullDim (B ⧸ J) = d) (Q : Ideal R) [Q.IsPrime] (sub : J ≤ Q.under B)
    (lower : (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Q)) : Q.under B = J := by
  let _ : J.IsPrime := prime
  let _ : FaithfulSMul (B ⧸ Q.under B) (R ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Ideal.algebraMap_quotient_injective
  rw [dimension_eq_of_integral_extension (R := B ⧸ Q.under B) (A := R ⧸ Q)] at lower
  by_contra ne
  obtain ⟨a,ha,out⟩ := Set.not_subset.mp (show ¬Q.under B ≤ J from fun h ↦ ne (h.antisymm sub))
  have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor sub)
    (Ideal.Quotient.factor_surjective sub)
    (mem_nonZeroDivisors_of_ne_zero (show Ideal.Quotient.mk J a ≠ 0 from fun eq ↦ out (Ideal.Quotient.eq_zero_iff_mem.mp eq)))
    (show Ideal.Quotient.factor sub (Ideal.Quotient.mk J a) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  rw [dimension] at drop
  have impossible := (add_le_add_left lower 1).trans drop
  exact (by exact_mod_cast Nat.not_succ_le_self d : ¬ (d : WithBot ℕ∞) + 1 ≤ d) impossible

/-- A prime section downstairs that meets the conductor open has a single
reduced component upstairs as soon as the dimension lower bound holds for
every upstairs component. This includes all special fibres over the boundary. -/
theorem finiteBirationalSection_prime_of_dimension (J : Ideal B) (prime : J.radical.IsPrime)
    (d : ℕ) (dimension : ringKrullDim (B ⧸ J.radical) = d)
    (c : B) (outside : c ∉ J.radical)
    (den : ∀ x : R, ∃ a : B, algebraMap B R a = algebraMap B R c * x)
    (lower : ∀ Q ∈ (J.map (algebraMap B R)).minimalPrimes, (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Q)) :
    (J.map (algebraMap B R)).radical.IsPrime := by
  apply finiteBirationalSection_prime_of_conductor J prime c den
  intro Q hQ
  let _ : Q.IsPrime := hQ.isPrime
  have sub : J.radical ≤ Q.under B := (hQ.isPrime.comap _).radical_le_iff.mpr
    (Ideal.map_le_iff_le_comap.mp hQ.le)
  have over := integralSection_contraction_of_dimension prime d dimension Q sub (lower Q hQ)
  exact fun h ↦ outside (over ▸ (show c ∈ Q.under B from h))

end FiniteProjection

section Dimension

variable (k : Type*) [Field k] {R : Type*} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]

include k

private theorem finiteTypeSection_singleCut {I : Ideal R} [I.IsPrime] {f : R}
    (P : Ideal R) (hP : P ∈ (I ⊔ Ideal.span {f}).minimalPrimes) :
    ringKrullDim (R ⧸ I) ≤ ringKrullDim (R ⧸ P) + 1 := by
  by_cases mem : f ∈ I
  · have cut : I ⊔ Ideal.span {f} = I := sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr mem)
    rw [cut,Ideal.minimalPrimes_eq_subsingleton_self,Set.mem_singleton_iff] at hP
    rw [hP]
    exact le_add_of_nonneg_right (by decide)
  let _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  let q := Ideal.Quotient.mk I
  let p := P.map q
  have inc : I ≤ P := le_sup_left.trans hP.le
  let _ : P.IsPrime := hP.isPrime
  let _ : p.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime inc
  have minimal : p ∈ (Ideal.span {q f}).minimalPrimes := by
    have eq := Ideal.minimalPrimes_map_of_surjective (f := q) Ideal.Quotient.mk_surjective (Ideal.span {f})
    rw [Ideal.map_span,Set.image_singleton,show RingHom.ker q = I from Ideal.mk_ker,sup_comm (Ideal.span {f}) I] at eq
    exact eq ▸ Set.mem_image_of_mem _ hP
  have nz : q f ≠ 0 := fun h ↦ mem (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have ne : p ≠ ⊥ := fun h ↦ nz (Ideal.mem_bot.mp (h ▸ minimal.le (Ideal.mem_span_singleton_self _)))
  have height : p.height = 1 := (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p minimal).antisymm
    (Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp ne))
  rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE inc)]
  exact (heightOne_quotient_dimension k p height).symm.le

/-- Every component of a cut by `r` equations has codimension at most `r`
inside its original integral affine component, including improper cuts. -/
theorem finiteTypeSection_componentDimension (forms : List R) (I : Ideal R) [I.IsPrime]
    (P : Ideal R) (minimal : P ∈ (I ⊔ Ideal.span {f | f ∈ forms}).minimalPrimes) :
    ringKrullDim (R ⧸ I) ≤ ringKrullDim (R ⧸ P) + forms.length := by
  induction forms generalizing I with
  | nil =>
    have eq : P = I := by
      simpa only [List.not_mem_nil,Set.ofPred_false,Ideal.span_empty,sup_bot_eq,
        Ideal.minimalPrimes_eq_subsingleton_self,Set.mem_singleton_iff] using minimal
    rw [eq]
    simp
  | cons f forms ih =>
    let H := Ideal.span {x | x ∈ forms}
    have split : I ⊔ Ideal.span {x | x ∈ f :: forms} = (I ⊔ Ideal.span {f}) ⊔ H := by
      rw [show {x | x ∈ f :: forms} = insert f {x | x ∈ forms} by ext; simp,Ideal.span_insert,sup_assoc]
    rw [split] at minimal
    let _ : P.IsPrime := minimal.isPrime
    obtain ⟨J,hJ,sub⟩ := Ideal.exists_minimalPrimes_le (show I ⊔ Ideal.span {f} ≤ P from le_sup_left.trans minimal.le)
    let _ : J.IsPrime := hJ.isPrime
    have tail : P ∈ (J ⊔ H).minimalPrimes := by
      refine ⟨⟨minimal.isPrime,sup_le sub (le_sup_right.trans minimal.le)⟩,?_⟩
      intro V hV vp
      exact minimal.2 ⟨hV.1,(sup_le_sup_right hJ.le H).trans hV.2⟩ vp
    have bound := ih J tail
    simpa only [List.length_cons,Nat.cast_succ,← add_assoc] using
      (finiteTypeSection_singleCut k J hJ).trans (add_le_add_left bound 1)

end Dimension

/-- For a finite birational map, pulling back a prime reduced section cut
out by its expected number of equations preserves irreducibility, provided
the target section meets the open defined by the conductor. -/
theorem finiteBirationalSection_prime_of_expectedDimension (k : Type*) [Field k]
    {B R : Type*} [CommRing B] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Algebra B R] [FaithfulSMul B R] [Algebra.IsIntegral B R] {r d : ℕ}
    (f : Fin r → B) (prime : (Ideal.span (Set.range f)).radical.IsPrime)
    (dimension : ringKrullDim (B ⧸ (Ideal.span (Set.range f)).radical) = d)
    (expected : ((d+r : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R)
    (c : B) (outside : c ∉ (Ideal.span (Set.range f)).radical)
    (den : ∀ x : R, ∃ a : B, algebraMap B R a = algebraMap B R c * x) :
    (Ideal.span (Set.range fun j ↦ algebraMap B R (f j))).radical.IsPrime := by
  let J := Ideal.span (Set.range f)
  let g (j) := algebraMap B R (f j)
  have mapped : J.map (algebraMap B R) = Ideal.span (Set.range g) := by
    change (Ideal.span _).map _ = _
    rw [Ideal.map_span,← Set.range_comp]; rfl
  rw [← mapped]
  apply finiteBirationalSection_prime_of_dimension J prime d dimension c outside den
  intro Q hQ
  rw [mapped] at hQ
  have lower := finiteTypeSection_componentDimension k (List.ofFn g) (⊥ : Ideal R) Q (by
    rw [bot_sup_eq,show {x | x ∈ List.ofFn g} = Set.range g by ext; exact List.mem_ofFn]
    exact hQ)
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R),List.length_ofFn] at lower
  apply (ENat.WithBot.add_le_add_natCast_right_iff (c := r)).mp
  simpa only [← Nat.cast_add] using expected.trans lower

end DimensionGrowth
