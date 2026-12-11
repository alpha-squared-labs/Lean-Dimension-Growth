/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFiltration
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.Tactic

/-! Affine plane Bézout with multiplicities via the degree filtration.
A finite quotient on which both equations vanish has dimension at most
the product of their degrees. This also applies to products of local
jet algebras and works over finite fields in arbitrary characteristic. -/

@[expose] public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth
variable {k : Type*} [Field k]

private theorem twice_planeBinomial (t : ℕ) : 2*(t+2).choose 2 = (t+2)*(t+1) := by
  rw [Nat.choose_two_right,show t+2-1=t+1 by omega,Nat.mul_div_cancel']
  simpa only [Nat.mul_comm (t+2) (t+1)] using (t+1).two_dvd_mul_add_one

/-- The exact dimension in the stable part of the affine plane curve's
degree filtration; the displayed form avoids subtraction and division. -/
theorem planeCurve_filteredRank (F : Poly k 2) (nz : F ≠ 0) (t : ℕ) (ht : F.totalDegree ≤ t) :
    2*finrank k (quotientPiece F t) + F.totalDegree^2 = F.totalDegree*(2*t+3) := by
  let d := F.totalDegree
  let H (a : ℕ) := restrictTotalDegree (Fin 2) k a
  let π := (Ideal.Quotient.mkₐ k (Ideal.span {F})).toLinearMap.comp (H t).subtype
  let μ : H (t-d) →ₗ[k] H t := (((LinearMap.mulLeft k F).comp (H (t-d)).subtype).codRestrict _
    fun p ↦ (mem_restrictTotalDegree ..).mpr ((totalDegree_mul ..).trans (by
      have := (mem_restrictTotalDegree ..).mp p.property
      change F.totalDegree+p.val.totalDegree ≤ t
      dsimp only [d] at this
      omega)))
  have inj : Function.Injective μ := fun p q h ↦ Subtype.ext (mul_left_cancel₀ nz (congrArg Subtype.val h))
  have ker : LinearMap.ker π = LinearMap.range μ := by
    ext p
    constructor
    · intro hp
      obtain ⟨g,eq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
        (show Ideal.Quotient.mk (Ideal.span {F}) p.val = 0 from hp))
      have bound := (mem_restrictTotalDegree ..).mp p.property
      by_cases z : g=0
      · exact ⟨0,Subtype.ext (by simp [eq,z])⟩
      rw [eq,totalDegree_mul_of_isDomain nz z] at bound
      exact ⟨⟨g,(mem_restrictTotalDegree ..).mpr (by dsimp only [d]; omega)⟩,Subtype.ext eq.symm⟩
    · rintro ⟨g,rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span {F}).mul_mem_right _
        (Ideal.subset_span (Set.mem_singleton _)))
  have rank := π.finrank_range_add_finrank_ker
  rw [ker,LinearMap.finrank_range_of_inj inj] at rank
  have hdim (a : ℕ) : finrank k (H a) = (a+2).choose 2 := by
    simpa only [H,Fintype.card_fin] using TauCeti.finrank_restrictTotalDegree (Fin 2) k a
  rw [hdim,hdim] at rank
  change finrank k (quotientPiece F t)+(t-d+2).choose 2=(t+2).choose 2 at rank
  change 2*finrank k (quotientPiece F t)+d^2 = d*(2*t+3)
  obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_le ht
  change t=d+u at eu
  rw [eu,Nat.add_sub_cancel_left] at rank
  rw [eu]
  nlinarith only [rank,twice_planeBinomial u,twice_planeBinomial (d+u)]

/-- The total length of any finite quotient cut out by two plane equations
with no common component is at most the product of their degrees. -/
theorem planeCurve_finiteQuotient_length (F G : Poly k 2) (irr : Irreducible F)
    (proper : ¬ F ∣ G) {A : Type*} [CommRing A] [Algebra k A] [Module.Finite k A]
    (φ : Poly k 2 →ₐ[k] A) (surj : Function.Surjective φ) (zeroF : φ F=0) (zeroG : φ G=0) :
    finrank k A ≤ F.totalDegree * G.totalDegree := by
  let d := F.totalDegree
  let m := G.totalDegree
  let I := Ideal.span {F}
  let π := Ideal.Quotient.mkₐ k I
  let : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  let ψ := Ideal.Quotient.liftₐ I φ (fun _ hg ↦ Ideal.span_singleton_le_iff_mem (RingHom.ker φ) |>.2 zeroF hg)
  let β := finBasis k A
  choose P hP using fun i ↦ surj (β i)
  let t := (∑ i, (P i).totalDegree)+d+m
  have ht : d ≤ t-m := by dsimp only [t]; omega
  have mt : m ≤ t := by dsimp only [t]; omega
  let ev := ψ.toLinearMap.comp (quotientPiece F t).subtype
  let lifts (i : Fin (finrank k A)) : quotientPiece F t :=
    ⟨π (P i),⟨P i,(mem_restrictTotalDegree ..).mpr (by
      have bound := Finset.single_le_sum (f:=fun j ↦ (P j).totalDegree) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
      dsimp only [t]
      omega)⟩,rfl⟩
  have full : Function.Surjective ev := by
    intro a
    refine ⟨∑ i, β.repr a i • lifts i,?_⟩
    have value (i : Fin (finrank k A)) : ev (lifts i)=β i := hP i
    simp only [map_sum,map_smul,value,β.sum_repr]
  let μ : quotientPiece F (t-m) →ₗ[k] quotientPiece F t :=
    (((LinearMap.mulLeft k (π G)).comp (quotientPiece F (t-m)).subtype).codRestrict _
      fun z ↦ by
        obtain ⟨p,hp⟩ := z.property
        have degree := (mem_restrictTotalDegree ..).mp p.property
        refine ⟨⟨G*p.val,(mem_restrictTotalDegree ..).mpr ((totalDegree_mul ..).trans ?_)⟩,?_⟩
        · change m+_≤t
          omega
        · exact (map_mul π G p.val).trans (congrArg (π G * ·) hp))
  have ng : π G ≠ 0 := fun e ↦ proper (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e))
  have inj : Function.Injective μ := fun p q h ↦ Subtype.ext (mul_left_cancel₀ ng (congrArg Subtype.val h))
  have ker : LinearMap.range μ ≤ LinearMap.ker ev := by
    rintro _ ⟨z,rfl⟩
    change ψ (π G*z.val) = 0
    rw [map_mul,show ψ (π G)=0 from zeroG,zero_mul]
  have cmp := Submodule.finrank_mono ker
  rw [LinearMap.finrank_range_of_inj inj] at cmp
  have ranks := ev.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr full, finrank_top] at ranks
  have h₁ := planeCurve_filteredRank F irr.ne_zero t (by change d≤t; omega)
  have h₂ := planeCurve_filteredRank F irr.ne_zero (t-m) ht
  change finrank k A ≤ d*m
  change 2*(finrank k (quotientPiece F t))+d^2=d*(2*t+3) at h₁
  change 2*(finrank k (quotientPiece F (t-m)))+d^2=d*(2*(t-m)+3) at h₂
  have eq := congrArg (fun a : ℕ ↦ d*(2*a+3)) (Nat.sub_add_cancel mt)
  nlinarith only [cmp,ranks,h₁,h₂,eq]

end DimensionGrowth
