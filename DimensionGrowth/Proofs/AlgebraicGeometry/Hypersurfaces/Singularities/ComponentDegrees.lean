/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDegree
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! The leading coefficient of a homogeneous quotient bounds the sum of
the embedded degrees of any distinct components of the same dimension. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

private abbrev gradedPiece {k : Type*} [Field k] {n : ℕ} (I : Ideal (Poly k n)) (t : ℕ) :=
  (homogeneousSubmodule (Fin n) k t).map (Ideal.Quotient.mkₐ k I).toLinearMap

private theorem homogeneous_representatives {k : Type*} [Field k] {n : ℕ}
    (I : Ideal (Poly k n)) (t : ℕ) :
    ∃ s : gradedPiece I t →ₗ[k] homogeneousSubmodule (Fin n) k t,
      ∀ x, Ideal.Quotient.mkₐ k I (s x).val = x.val := by
  let H := homogeneousSubmodule (Fin n) k t
  let q := Ideal.Quotient.mkₐ k I
  let π := (q.toLinearMap.comp H.subtype).codRestrict (gradedPiece I t)
    fun a ↦ ⟨a.val,a.property,rfl⟩
  have surj : Function.Surjective π := by
    rintro ⟨_,p,hp,rfl⟩
    exact ⟨⟨p,hp⟩,rfl⟩
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  exact ⟨s,fun x ↦ congrArg Subtype.val (DFunLike.congr_fun hs x)⟩

/-- A homogeneous separator vanishes on every other component and survives
on the chosen one. Only pairwise incomparability of the primes is used. -/
theorem homogeneous_component_separator {k ι : Type*} [Field k] [Fintype ι] {n : ℕ}
    (P : ι → Ideal (Poly k n)) (hP : ∀ i, IsProjectiveIdeal (P i))
    (incomp : ∀ i j, i ≠ j → ¬ P i ≤ P j) (i : ι) :
    ∃ r : ℕ, ∃ g : Poly k n, g.IsHomogeneous r ∧ g ∉ P i ∧ ∀ j, j ≠ i → g ∈ P j := by
  classical
  have sep (j : ι) (hj : j ≠ i) : ∃ b : ℕ, ∃ f : Poly k n,
      f.IsHomogeneous b ∧ f ∈ P j ∧ f ∉ P i := by
    obtain ⟨p,hjp,hip⟩ := Set.not_subset.mp (incomp j i hj)
    have h : ∃ t : ℕ, homogeneousComponent t p ∉ P i := by
      by_contra! h
      apply hip
      rw [← sum_homogeneousComponent p]
      exact (P i).sum_mem fun _ _ ↦ h _
    obtain ⟨t,ht⟩ := h
    exact ⟨t,_,homogeneousComponent_isHomogeneous t p,(hP j).1 _ hjp t,ht⟩
  have allSep (s : Finset ι) : ∃ r : ℕ, ∃ g : Poly k n,
      g.IsHomogeneous r ∧ g ∉ P i ∧ ∀ j ∈ s, j ≠ i → g ∈ P j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,1,isHomogeneous_one _ _,(hP i).2.1.one_notMem,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨r,g,hg,ng,mem⟩ := ih
      by_cases eq : j = i
      · exact ⟨r,g,hg,ng,fun b hb hbi ↦ mem b ((Finset.mem_insert.mp hb).resolve_left (eq ▸ hbi)) hbi⟩
      obtain ⟨v,f,hf,mf,nf⟩ := sep j eq
      refine ⟨r+v,g*f,hg.mul hf,fun h ↦ ((hP i).2.1.mem_or_mem h).elim ng nf,?_⟩
      intro b hb hbi
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (P b).mul_mem_left g mf
      · exact (P b).mul_mem_right f (mem b hb hbi)
  obtain ⟨r,g,hg,ng,mem⟩ := allSep Finset.univ
  exact ⟨r,g,hg,ng,fun j ↦ mem j (Finset.mem_univ _)⟩

/-- After one fixed shift of the degree, all the component pieces inject
together into the original homogeneous quotient. The shift can depend on
the ideals; it disappears from the leading coefficient. -/
theorem componentHilbert_sum_le {k ι : Type*} [Field k] [Fintype ι] {n : ℕ}
    (I : Ideal (Poly k n)) (P : ι → Ideal (Poly k n)) (below : ∀ i, I ≤ P i)
    (hP : ∀ i, IsProjectiveIdeal (P i)) (incomp : ∀ i j, i ≠ j → ¬ P i ≤ P j) :
    ∃ D : ℕ, ∀ t, ∑ i, hilbertFunction (P i) t ≤ hilbertFunction I (t+D) := by
  classical
  choose r g hg ng mem using homogeneous_component_separator P hP incomp
  choose a ha using fun i ↦ (hP i).2.2
  let D := ∑ i, r i
  have le (i : ι) : r i ≤ D := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (r j)) (Finset.mem_univ i)
  let f (i : ι) := g i * X (a i)^(D-r i)
  have hom (i : ι) : (f i).IsHomogeneous D := by
    simpa only [Nat.add_sub_of_le (le i)] using (hg i).mul (isHomogeneous_X_pow (a i) (D-r i))
  have nf (i : ι) : f i ∉ P i := fun h ↦ ((hP i).2.1.mem_or_mem h).elim (ng i)
    (fun hm ↦ ha i ((hP i).2.1.mem_of_pow_mem _ hm))
  have other (i j : ι) (hne : i ≠ j) : f i ∈ P j := (P j).mul_mem_right _ (mem i j hne.symm)
  refine ⟨D,fun t ↦ ?_⟩
  choose s hs using fun i ↦ homogeneous_representatives (P i) t
  let q := Ideal.Quotient.mkₐ k I
  let L (i : ι) : ((j : ι) → gradedPiece (P j) t) →ₗ[k] Poly k n := (LinearMap.mulRight k (f i)).comp
    ((homogeneousSubmodule (Fin n) k t).subtype.comp ((s i).comp (LinearMap.proj i)))
  let μ := (q.toLinearMap.comp (∑ i, L i)).codRestrict (gradedPiece I (t+D)) fun x ↦ by
    refine ⟨∑ i, L i x, Submodule.sum_mem _ fun i _ ↦ ?_, by simp [q]⟩
    exact IsHomogeneous.mul (s i (x i)).property (hom i)
  have ker (x : (i : ι) → gradedPiece (P i) t) (hx : μ x = 0) : x = 0 := by
    have hzero := congrArg Subtype.val hx
    change q ((∑ i, L i) x) = 0 at hzero
    rw [LinearMap.sum_apply] at hzero
    have hm := Ideal.Quotient.eq_zero_iff_mem.mp hzero
    funext j
    let : (P j).IsPrime := (hP j).2.1
    let π := Ideal.Quotient.mkₐ k (P j)
    have vanish : π (∑ i, L i x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (below j hm)
    rw [map_sum, Finset.sum_eq_single j] at vanish
    · change π ((s j (x j)).val * f j) = 0 at vanish
      rw [map_mul] at vanish
      exact Subtype.ext ((hs j (x j)).symm.trans ((mul_eq_zero.mp vanish).resolve_right
        (fun hz ↦ nf j (Ideal.Quotient.eq_zero_iff_mem.mp hz))))
    · intro i _ hij
      change π ((s i (x i)).val * f i) = 0
      rw [map_mul, show π (f i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (other i j hij), mul_zero]
    · simp
  have inj : Function.Injective μ := fun x y h ↦ sub_eq_zero.mp
    (ker (x-y) ((μ.map_sub x y).trans (sub_eq_zero.mpr h)))
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  let : ∀ i, Module.Free k (gradedPiece (P i) t) := fun _ ↦ Module.Free.of_divisionRing k _
  rw [Module.finrank_pi_fintype] at bound
  exact bound

/-- Bound the sum of the embedded degrees, even when the original ideal
has nilpotents. Every prime in the family must have the indicated dimension. -/
theorem componentDegree_sum_le {k ι : Type*} [Field k] [Fintype ι] {n d δ : ℕ}
    (I : Ideal (Poly k n)) (degree : DimDegree I d δ) (P : ι → Ideal (Poly k n))
    (below : ∀ i, I ≤ P i) (hP : ∀ i, IsProjectiveIdeal (P i))
    (incomp : ∀ i j, i ≠ j → ¬ P i ≤ P j) (e : ι → ℕ) (he : ∀ i, DimDegree (P i) d (e i)) :
    ∑ i, e i ≤ δ := by
  classical
  obtain ⟨Q,_,dq,cq,T,hT⟩ := degree
  choose p _ dp cp s hs using he
  obtain ⟨D,bound⟩ := componentHilbert_sum_le I P below hP incomp
  let A := (∑ i, p i) - Polynomial.taylor (D:ℚ) Q
  have deg : A.natDegree ≤ d := (Polynomial.natDegree_sub_le ..).trans (max_le
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (dp i).le) (by simp [dq]))
  have coeff : A.coeff d * (d.factorial : ℚ) = (∑ i, e i : ℕ) - (δ : ℚ) := by
    have eq : (Polynomial.taylor (D:ℚ) Q).coeff d = Q.leadingCoeff := by
      rw [← dq, Polynomial.coeff_taylor_natDegree]
    simp only [A, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, eq, sub_mul, Finset.sum_mul,
      Nat.cast_sum]
    rw [cq]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simpa [Polynomial.leadingCoeff,dp] using cp i
  by_contra! bad
  have lc : 0 < A.coeff d := by
    have : 0 < A.coeff d * (d.factorial : ℚ) := coeff ▸ sub_pos.mpr (by exact_mod_cast bad)
    exact pos_of_mul_pos_left this (by positivity)
  have lead : 0 < A.leadingCoeff := by
    rwa [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero deg lc.ne']
  obtain ⟨t,ht,hpos⟩ := ((Filter.eventually_ge_atTop (T+∑ i, s i)).and (eventually_pos_eval_nat A lead)).exists
  have each (i : ι) : s i ≤ t := (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (s j))
    (Finset.mem_univ i)).trans ((Nat.le_add_left ..).trans ht)
  have hQ : T ≤ t+D := by omega
  simp only [A, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.taylor_apply,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    ← Nat.cast_add, hT _ hQ, hs _ _ (each _), ← Nat.cast_sum, sub_pos] at hpos
  exact (bound t).not_gt (by exact_mod_cast hpos)

end DimensionGrowth
