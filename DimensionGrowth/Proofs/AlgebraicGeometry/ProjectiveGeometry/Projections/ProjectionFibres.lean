/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.LinearSections
public import DimensionGrowth.Statements.Arithmetic
import Mathlib.NumberTheory.Height.MvPolynomial

/-! The exact geometric fibre multiplicity and the relative height loss
in the bounded birational projection. The geometric argument allows a linear cut to contain an
entire intermediate component. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

private theorem finite_prime_chart_subsingleton {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}
    (P : Ideal (Poly k n)) (hp : IsProjectiveIdeal P) (L : Poly k n) (hl : L.IsHomogeneous 1)
    (finite : {z ∈ zeroLocus k P | eval z L = 1}.Finite) :
    {z ∈ zeroLocus k P | eval z L = 1}.Subsingleton := by
  classical
  let : P.IsPrime := hp.2.1
  intro x hx y hy
  have nz : L ∉ P := fun h ↦ one_ne_zero (hx.2.symm.trans (hx.1 _ h))
  funext i
  let T := finite.toFinset.image (fun z ↦ z i)
  let H (a : k) := X i - C a * L
  have van : L * ∏ a ∈ T, H a ∈ P := by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) P]
    intro z hz
    change eval z _ = _
    rw [map_mul,map_prod]
    by_cases h : eval z L = 0
    · simp [h]
    let w := (eval z L)⁻¹ • z
    have hw : w ∈ finite.toFinset := finite.mem_toFinset.mpr
      ⟨homogeneous_zeroLocus_smul P hp.1 hz _,by simp [w,hl.eval_smul,h]⟩
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_image_of_mem (fun z ↦ z i) hw)
    simp only [H,map_sub,eval_X,map_mul,eval_C,w,Pi.smul_apply,smul_eq_mul]
    field_simp
    simp
  obtain ⟨a,_,ha⟩ := hp.2.1.prod_mem_iff.mp ((hp.2.1.mem_or_mem van).resolve_left nz)
  have value {z : Vec k n} (hz : z ∈ zeroLocus k P) (hL : eval z L = 1) : z i = a := by
    have eq : eval z (H a) = 0 := hz _ ha
    simpa [H,hL,sub_eq_zero] using eq
  exact (value hx.1 hx.2).trans (value hy.1 hy.2).symm

/-- A finite nonzero vector fibre of a linear projection of the cone
contains at most the embedded degree of the projective variety. -/
theorem finiteLinearFibre_card {k : Type*} [Field k] [IsAlgClosed k] {n m d δ : ℕ}
    (I : Ideal (Poly k n)) (hi : IsProjectiveIdeal I) (degree : DimDegree I d δ) (pos : 0 < δ)
    (L : Fin m → Poly k n) (hl : ∀ i, (L i).IsHomogeneous 1) (y : Vec k m) (ny : y ≠ 0)
    (finite : {x ∈ zeroLocus k I | ∀ i, eval x (L i) = y i}.Finite) :
    {x ∈ zeroLocus k I | ∀ i, eval x (L i) = y i}.ncard ≤ δ := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := Function.ne_iff.mp ny
  let H := C (y j)⁻¹ * L j
  have hh : H.IsHomogeneous 1 := (hl j).C_mul _
  let f (i) := L i - C (y i) * H
  let fs := List.ofFn f
  let J := I ⊔ Ideal.span {g | g ∈ fs}
  have eq (x : Vec k n) : (x ∈ zeroLocus k I ∧ ∀ i, eval x (L i) = y i) ↔
      x ∈ zeroLocus k J ∧ eval x H = 1 := by
    constructor
    · rintro ⟨hx,hy⟩
      have h1 : eval x H = 1 := by simp [H,hy,hj]
      have sub : J ≤ vanishingIdeal k {x} := sup_le
        (fun g hg ↦ (mem_vanishingIdeal_singleton_iff _ _).mpr (hx _ hg)) (Ideal.span_le.mpr (by
          intro g hg
          obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
          exact (mem_vanishingIdeal_singleton_iff _ _).mpr (by
            change eval x (f i) = 0; simp [f,h1,hy])))
      exact ⟨fun g hg ↦ (mem_vanishingIdeal_singleton_iff _ _).mp (sub hg),h1⟩
    · rintro ⟨hx,h1⟩
      refine ⟨zeroLocus_anti_mono (show I ≤ J from le_sup_left) hx,fun i ↦ ?_⟩
      have v : eval x (f i) = 0 := hx _ ((show Ideal.span {g | g ∈ fs} ≤ J from le_sup_right)
        (Ideal.subset_span (List.mem_ofFn.mpr ⟨i,rfl⟩)))
      simpa [f,h1,sub_eq_zero] using v
  obtain ⟨pieces,budget,good,cov⟩ := (prime_degreeCover I hi degree pos).linearSections fs (by
    intro g hg; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    exact (hl i).sub (hh.C_mul _))
  let T := finite.toFinset
  let part (u : Ideal (Poly k n) × ℕ × ℕ) := T.filter (· ∈ zeroLocus k u.1)
  apply (Set.ncard_eq_toFinset_card _ finite).le.trans
  apply (cardinal_le_cover_sum T pieces part (fun u ↦ u.2.2) ?_ ?_).trans budget
  · intro x hx
    have ⟨vx,hx1⟩ := (eq x).mp (finite.mem_toFinset.mp hx)
    have nz : x ≠ 0 := fun h ↦ by
      have h0 := hh.eval_smul (0:k) x
      rw [zero_smul,pow_one,zero_mul,← h] at h0
      exact one_ne_zero (hx1.symm.trans h0)
    obtain ⟨u,hu,hp⟩ := (cov x nz).mp vx
    exact ⟨u,hu,Finset.mem_filter.mpr ⟨hx,hp⟩⟩
  · intro u hu
    have incl : {x ∈ zeroLocus k u.1 | eval x H = 1} ⊆
        {x ∈ zeroLocus k I | ∀ i, eval x (L i) = y i} := fun x hx ↦
      (eq x).mpr ⟨zeroLocus_anti_mono (good u hu).1 hx.1,hx.2⟩
    have one := finite_prime_chart_subsingleton u.1 (good u hu).2.1 H hh (finite.subset incl)
    apply (Finset.card_le_one.mpr ?_).trans (good u hu).2.2.1
    intro x hx z hz
    obtain ⟨xt,xp⟩ := Finset.mem_filter.mp hx
    obtain ⟨zt,zp⟩ := Finset.mem_filter.mp hz
    exact one ⟨xp,((eq x).mp (finite.mem_toFinset.mp xt)).2⟩ ⟨zp,((eq z).mp (finite.mem_toFinset.mp zt)).2⟩

/-- The height loss for bounded integral matrices depends only on the
source dimension, the coefficient bound and the number field. The number
of output rows may vary. -/
theorem intMap_height_bound (K : Type*) [Field K] [NumberField K] (n h : ℕ) [Nonempty (Fin n)] :
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
      (∀ i j, (A i j).natAbs ≤ h) → ∀ x : Vec K n, Height.mulHeight (intMap A x) ≤ c * Height.mulHeight x := by
  classical
  let T := Finset.Icc (-(h:ℤ)) (h:ℤ)
  let z (i : T) := (i.val : K)
  let c := (Nat.card (Fin n) ^ Height.totalWeight K : ℝ) * Height.mulHeight z
  refine ⟨c,mul_pos (by have := Nat.card_pos (α := Fin n); positivity) (Height.mulHeight_pos _),?_⟩
  intro m A ha x
  let sel (u : Fin m × Fin n) : T := ⟨A u.1 u.2,Finset.mem_Icc.mpr (by
    have le := ha u.1 u.2
    omega)⟩
  have bound := Height.mulHeight_linearMap_apply_le (z ∘ sel) x
  apply bound.trans
  apply mul_le_mul_of_nonneg_right _ (Height.mulHeight_pos x).le
  exact mul_le_mul_of_nonneg_left (Height.mulHeight_comp_le sel z) (by positivity)

end DimensionGrowth
