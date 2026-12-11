/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleStrata
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.InnerProjectionGenericFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedSpecialBoundary
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Ideal.Height

/-! A uniform bound on the intrinsic open/closed stratification of a
constructible geometric support. Its successive relative interiors use no
choices of polynomial presentation or field of definition. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
variable {K : Type} [Field K] {n : ℕ} (S : Set (Vec K n))
local notation "cl" A:arg => zeroLocus K (vanishingIdeal K A)

def supportRemainder (T : Set (Vec K n)) : Set (Vec K n) := T ∩ cl ((cl T) \ T)

def supportLayerRemainder : ℕ → Set (Vec K n)
  | 0 => S
  | i+1 => supportRemainder (supportLayerRemainder i)

private theorem remainder_constructible {T : Set (Vec K n)} (cx : ∃ b, complexity T b) :
    ∃ b, complexity (supportRemainder T) b := by
  obtain ⟨b,hb⟩ := cx
  obtain ⟨d,hd⟩ := zeroLocus_complexity (vanishingIdeal K ((cl T) \ T))
  exact ⟨_,hb.inter hd⟩

/-- A prime over the closure of the next remainder strictly specializes
some prime of the present closure. -/
theorem supportRemainder_primeBelow {T : Set (Vec K n)} (cx : ∃ b, complexity T b)
    (p : Ideal (Poly K n)) [p.IsPrime] (above : vanishingIdeal K (supportRemainder T) ≤ p) :
    ∃ q : Ideal (Poly K n), q.IsPrime ∧ vanishingIdeal K T ≤ q ∧ q < p := by
  let B := (cl T) \ T
  have TB : vanishingIdeal K T ≤ vanishingIdeal K B := fun _ hf _ hx ↦ hx.1 _ hf
  have Bp : vanishingIdeal K B ≤ p := fun _ hf ↦ above (fun _ hx ↦ hx.2 _ hf)
  obtain ⟨q,minq,qp⟩ := Ideal.exists_minimalPrimes_le (TB.trans Bp)
  refine ⟨q,minq.isPrime,minq.le,lt_of_le_of_ne qp ?_⟩
  rintro rfl
  have minB : q ∈ (vanishingIdeal K B).minimalPrimes :=
    ⟨⟨minq.isPrime,Bp⟩,fun r hr below ↦ minq.2 ⟨hr.1,TB.trans hr.2⟩ below⟩
  obtain ⟨D,nz,test⟩ := constructible_constantOnPrimeOpen q minq.isPrime cx
  have meets (Z : Set (Vec K n)) (minZ : q ∈ (vanishingIdeal K Z).minimalPrimes) :
      ∃ x ∈ Z, x ∈ zeroLocus K q ∧ eval x D ≠ 0 := by
    by_contra! none
    exact nz ((minimalComponent_intersection_ideal Z q minZ) ▸
      (show D ∈ vanishingIdeal K (Z ∩ zeroLocus K q) from fun x hx ↦ none x hx.1 hx.2))
  obtain ⟨x,hx,onx,nx⟩ := meets T minq
  obtain ⟨y,hy,ony,ny⟩ := meets B minB
  exact hy.2 ((test x onx nx y ony ny).mp hx)

private theorem layer_height (cx : ∃ b, complexity S b) (i : ℕ) :
    (∃ b, complexity (supportLayerRemainder S i) b) ∧
    ∀ (p : Ideal (Poly K n)) (_ : p.IsPrime), vanishingIdeal K (supportLayerRemainder S i) ≤ p →
      (i : ℕ∞) ≤ p.height := by
  induction i with
  | zero => exact ⟨cx,fun _ _ _ ↦ bot_le⟩
  | succ i ih =>
    refine ⟨remainder_constructible ih.1,?_⟩
    intro p prime above
    obtain ⟨q,hq,below,lt⟩ := supportRemainder_primeBelow ih.1 p above
    have := Ideal.height_add_one_le_of_lt_of_isPrime lt
    exact (add_le_add_left (ih.2 q hq below) 1).trans this

/-- In affine n-space the first n+1 relative interiors exhaust the
support, uniformly over the field and the input equations. -/
theorem supportLayerRemainder_exhausts (cx : ∃ b, complexity S b) : supportLayerRemainder S (n+1) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  let p := vanishingIdeal K {x}
  have above : vanishingIdeal K (supportLayerRemainder S (n+1)) ≤ p :=
    vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hx)
  have low := (layer_height S cx (n+1)).2 p inferInstance above
  have high : (p.height : WithBot ℕ∞) ≤ n := (Ideal.height_le_ringKrullDim_of_ne_top
    (Ideal.IsPrime.ne_top' (I := p))).trans (by
    simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field])
  have le : (n+1 : ℕ) ≤ n := by exact_mod_cast (WithBot.coe_le_coe.mpr low).trans high
  omega

end DimensionGrowth.Deligne
