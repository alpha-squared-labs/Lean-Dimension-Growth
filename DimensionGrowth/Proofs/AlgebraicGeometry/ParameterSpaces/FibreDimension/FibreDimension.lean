/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreRelations
public import DimensionGrowth.Statements.Sources
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! The fibre-dimension inequality for constructible sets with dimension computed from their
affine coordinate rings. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- A chain on a closed set is contained in one of its irreducible
components. This formulation also applies to an empty closed set. -/
theorem quotientDimension_of_components {A : Type*} [CommRing A] (I : Ideal A)
    {v : WithBot ℕ∞} (h : ∀ P ∈ I.minimalPrimes, ringKrullDim (A ⧸ P) ≤ v) :
    ringKrullDim (A ⧸ I) ≤ v := by
  rw [ringKrullDim_quotient, Order.krullDim]
  refine iSup_le fun l ↦ ?_
  obtain ⟨P,hP,hhead⟩ := Ideal.exists_minimalPrimes_le (J := l.head.val.asIdeal) l.head.property
  let c : LTSeries (PrimeSpectrum.zeroLocus (R := A) P) :=
    { length := l.length
      toFun := fun i ↦ ⟨(l i).val, hhead.trans (l.head_le i)⟩
      step := fun i ↦ l.step i }
  have hc := Order.LTSeries.length_le_krullDim c
  rw [← ringKrullDim_quotient] at hc
  exact hc.trans (h P hP)

/-- Among finitely many algebra generators one can choose a transcendence
basis. Relations for every selection of e+1 generators bound its size. -/
private theorem relative_trdeg_of_relations {B A : Type} [CommRing B] [Nontrivial B] [CommRing A] [IsDomain A]
    [Algebra B A] [FaithfulSMul B A] {n e : ℕ} (x : Fin n → A)
    (gen : Algebra.adjoin B (Set.range x) = ⊤)
    (rel : ∀ a : Fin (e+1) → Fin n, ¬AlgebraicIndependent B (x ∘ a)) :
    (Algebra.trdeg B A).toNat ≤ e := by
  classical
  let : Algebra.IsIntegral (Algebra.adjoin B (Set.range x)) A :=
    Algebra.isIntegral_of_surjective fun a ↦ ⟨⟨a, gen ▸ Algebra.mem_top⟩, rfl⟩
  obtain ⟨t,ht,basis⟩ := exists_isTranscendenceBasis_subset (R := B) (Set.range x)
  let : Finite t := ((Set.finite_range x).subset ht).to_subtype
  let := Fintype.ofFinite t
  have hcard : Fintype.card t ≤ e := by
    by_contra! h
    obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
      (by simpa only [Fintype.card_fin] using Nat.succ_le_of_lt h : Fintype.card (Fin (e+1)) ≤ Fintype.card t)
    choose a ha using fun i ↦ ht (p i).property
    apply rel a
    have he : x ∘ a = Subtype.val ∘ p := funext ha
    rw [he]
    exact basis.1.comp p p.injective
  simpa only [← basis.cardinalMk_eq_trdeg, Cardinal.toNat_mk, Nat.card_eq_fintype_card] using hcard

private theorem componentDimension_of_fibres {k : Type} [Field k] [IsAlgClosed k] {n m e : ℕ}
    (S : Set (Vec k n)) (cs : ∃ b, complexity S b) (f : Fin m → Poly k n)
    (fib : ∀ y : Vec k m, dimAtMost {x | x ∈ S ∧ ∀ i, eval x (f i) = y i} e)
    (P : Ideal (Poly k n)) (hP : P ∈ (vanishingIdeal k S).minimalPrimes) :
    ringKrullDim (Poly k n ⧸ P) ≤ affineDim ((fun x i ↦ eval x (f i)) '' S) + e := by
  classical
  let A := Poly k n ⧸ P
  let : P.IsPrime := hP.isPrime
  let q := Ideal.Quotient.mkₐ k P
  let x : Fin n → A := fun i ↦ q (X i)
  let b := q.comp (aeval f)
  let B := b.range
  let : FaithfulSMul k B := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k B).injective
  let : Algebra.FiniteType k B := Algebra.FiniteType.of_surjective b.rangeRestrict b.rangeRestrict_surjective
  let : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType k B A
  have gen : Algebra.adjoin B (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
    intro z
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective (I := P) z
    refine ⟨map (algebraMap k B) g, ?_⟩
    have hq : aeval (R := k) x = q := by ext i; simp [x]
    rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq, ← aeval_def, hq]
    rfl
  have hrel := relative_trdeg_of_relations x gen (e := e) (fun a ↦ by
    obtain ⟨T,hT⟩ := constructible_fibre_relations S cs f a (Nat.lt_succ_self e) fib
    exact generic_fibre_relation S P hP f a T hT)
  let Y := (fun (z : Vec k n) i ↦ eval z (f i)) '' S
  let J := vanishingIdeal k Y
  have ker (g : Poly k m) (hg : g ∈ J) : b.rangeRestrict g = 0 := by
    apply Subtype.ext
    change q (aeval f g) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr (hP.le ?_)
    intro z hz
    have hv := hg _ (Set.mem_image_of_mem _ hz)
    rw [comp_aeval_apply]
    exact hv
  let φ := Ideal.Quotient.lift J b.rangeRestrict.toRingHom ker
  have surj : Function.Surjective φ := fun z ↦ by
    obtain ⟨g,rfl⟩ := b.rangeRestrict_surjective z
    exact ⟨Ideal.Quotient.mk J g, rfl⟩
  have hB : ringKrullDim B ≤ affineDim Y := ringKrullDim_le_of_surjective φ surj
  have hdim : ringKrullDim A ≤ ringKrullDim B + e := by
    rw [finiteType_dimension_eq_trdeg (k := k), finiteType_dimension_eq_trdeg (k := k),
      ← trdeg_add_eq k B (A := A), Cardinal.toNat_add trdeg_lt_aleph0_of_finiteType trdeg_lt_aleph0_of_finiteType]
    exact_mod_cast Nat.add_le_add_left hrel (Algebra.trdeg k B).toNat
  exact hdim.trans (add_le_add_left hB e)

/-- Constructibility gives the generic component of each fibre a
nonzero relative equation for every e+1 coordinates. Adding the two
transcendence degrees yields the dimension inequality. -/
theorem constructible_fibre_dimension {k : Type} [Field k] [IsAlgClosed k] {n m e : ℕ}
    (S : Set (Vec k n)) (cs : ∃ b, complexity S b) (f : Fin m → Poly k n)
    (fib : ∀ y : Vec k m, dimAtMost {x | x ∈ S ∧ ∀ i, eval x (f i) = y i} e) :
    affineDim S ≤ affineDim ((fun x i ↦ eval x (f i)) '' S) + e :=
  quotientDimension_of_components (vanishingIdeal k S) (componentDimension_of_fibres S cs f fib)
/-- The constructible affine fibre-dimension inequality over algebraically closed fields of
characteristic zero.

The proof adds relative and base transcendence degrees on the irreducible components of
the source closure. `constructible_fibre_dimension` works over arbitrary algebraically
closed fields. The cited Stacks tags concern dimension in the scheme-theoretic setting.

For the dimension-theoretic ingredients, see the Stacks Project, Tags 0BAG and 0A21. -/
theorem geometricBackground : Claim.geometricBackground := by
  intro k _ _ _ n m S f d e cs _ hd fib
  rw [← hd]
  exact constructible_fibre_dimension S cs f fib

end DimensionGrowth
