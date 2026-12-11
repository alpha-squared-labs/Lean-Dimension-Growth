/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.QuadraticLevelDimension
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import all DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Units
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Nullstellensatz

/-! A two-dimensional nonzero affine fibre of at least three independent quaternary
quadrics yields a hyperplane on which the output is proportional to that
fibre value. All dimension tests concern ideals in the source. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem surfaceFibre_primeFactor {f : ℕ} (G : Fin f → Poly k 4) (quad : ∀ j,(G j).IsHomogeneous 2)
    (F : Poly k 4) (hom : F.IsHomogeneous 2) (b : k) (nb : b≠0) (X : Set (Vec k 4))
    (dim : 2≤affineDim X) (van : ∀ j,∀ x∈X,eval x (G j)=0) (slice : ∀ x∈X,eval x F=b)
    (nonzero : ∃ j,G j≠0) :
    ∃ L : Poly k 4,Prime L ∧ L.IsHomogeneous L.totalDegree ∧ ∀ j,L∣G j := by
  classical
  let I := vanishingIdeal k X
  let J := Ideal.span (Set.range G)
  have proper : I≠⊤ := by
    intro eq
    change 2≤ringKrullDim (Poly k 4 ⧸ I) at dim
    rw [eq,ringKrullDim_eq_bot_of_subsingleton] at dim
    exact (by decide : ¬(2:WithBot ℕ∞)≤⊥) dim
  obtain ⟨P,hP,topDim⟩ := maximal_quotient_component I proper
  have := hP.isPrime
  have mem : J≤I := Ideal.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact van j)
  obtain ⟨R,hR,rp⟩ := Ideal.exists_minimalPrimes_le (mem.trans hP.le)
  have homJ : J.IsHomogeneous (homogeneousSubmodule (Fin 4) k) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨j,rfl⟩
    exact ⟨2,quad j⟩
  have homR := homogeneous_minimal_prime homJ hR
  have nz : F-C b∉R := by
    intro hr
    have c := homogeneousComponent_mem_of_mem homR hr 0
    rw [homogeneousComponent_zero,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_C,hom.coeff_eq_zero (d:=0) (by simp)] at c
    simp only [ite_true,zero_sub,map_neg] at c
    exact hR.isPrime.ne_top (R.eq_top_of_isUnit_mem c ((isUnit_iff_ne_zero.mpr nb).map C).neg)
  have sl : F-C b∈I := fun x hx ↦ by change eval x (F-C b)=0;rw [map_sub,eval_C,slice x hx,sub_self]
  have := hR.isPrime
  have large := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor rp)
    (Ideal.Quotient.factor_surjective rp)
    (mem_nonZeroDivisors_of_ne_zero (show Ideal.Quotient.mk R (F-C b)≠0 from
      fun z ↦ nz (Ideal.Quotient.eq_zero_iff_mem.mp z)))
    (show Ideal.Quotient.factor rp (Ideal.Quotient.mk R (F-C b))=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hP.le sl))
  rw [topDim] at large
  have rgen (j) : G j∈R := hR.le (Ideal.subset_span (Set.mem_range_self j))
  obtain ⟨j,jne⟩ := nonzero
  have nonbot : R≠⊥ := fun eq ↦ jne (show G j∈(⊥ : Ideal (Poly k 4)) from eq ▸ rgen j)
  obtain ⟨L,lr,prime⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hR.isPrime nonbot
  let D := Ideal.span {L}
  have : D.IsPrime := (Ideal.span_singleton_prime prime.ne_zero).mpr prime
  have dr : D≤R := (Ideal.span_singleton_le_iff_mem _).mpr lr
  have same : D=R := by
    by_contra ne
    obtain ⟨q,qr,qd⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne dr ne)
    have dim₁ := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor dr) (Ideal.Quotient.factor_surjective dr)
      (mem_nonZeroDivisors_of_ne_zero (show Ideal.Quotient.mk D q≠0 from
        fun z ↦ qd (Ideal.Quotient.eq_zero_iff_mem.mp z)))
      (show Ideal.Quotient.factor dr (Ideal.Quotient.mk D q)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr qr)
    have dim₂ := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero prime.ne_zero)
    have d : (5:WithBot ℕ∞)≤ringKrullDim (Poly k 4) :=
      (add_le_add_left (add_le_add_left (add_le_add_left dim 1 |>.trans large) 1 |>.trans dim₁) 1).trans dim₂
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin] at d
    exact (by decide : ¬(5:WithBot ℕ∞)≤4) d
  have homogeneous (i) (low : i<L.totalDegree) : homogeneousComponent i L=0 := by
    by_contra nz
    have mem : homogeneousComponent i L∈D := same.symm ▸ homogeneousComponent_mem_of_mem homR lr i
    exact low.not_ge ((totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp mem) nz).trans
      (homogeneousComponent_isHomogeneous i L).totalDegree_le)
  have eq := sum_homogeneousComponent L
  rw [Finset.sum_range_succ,Finset.sum_eq_zero (fun i hi ↦ homogeneous i (Finset.mem_range.mp hi)),zero_add] at eq
  exact ⟨L,prime,(congrArg (fun f : Poly k 4 ↦ f.IsHomogeneous L.totalDegree) eq).mp
    (homogeneousComponent_isHomogeneous L.totalDegree L),
    fun i ↦ Ideal.mem_span_singleton.mp (show G i∈D from same.symm ▸ rgen i)⟩

/-- The common hyperplane equation divides the homogeneous
proportionality equations of the nonzero output. This conclusion does not
require generic finiteness or a restriction on the zero fibre. -/
theorem quaternarySurfaceFibre_linearFactor_of_three {f : ℕ} (hf : 3≤f) (M : NormalForms k 4 f) (y : Vec k f) (ny : y≠0)
    (dim : 2≤affineDim (M.fiber y)) :
    ∃ (i : Fin f) (L : Poly k 4), y i≠0 ∧ Prime L ∧ L.IsHomogeneous 1 ∧
      ∀ j,L∣C (y i)*M.outputs j-C (y j)*M.outputs i := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ny
  change y i≠0 at hi
  let G (j) := C (y i)*M.outputs j-C (y j)*M.outputs i
  have quad (j) : (G j).IsHomogeneous 2 := ((M.quadratic j).C_mul _).sub ((M.quadratic i).C_mul _)
  have notLine (L : Poly k 4) (line : ∀ j,∃ c : k,G j=c • L) : False := by
    let v : Fin 2 → Poly k 4 := ![M.outputs i,L]
    let S := Submodule.span k (Set.range v)
    have : Module.Finite k S := Module.Finite.span_of_finite k (Set.finite_range v)
    have vi : M.outputs i∈S := Submodule.subset_span (Set.mem_range_self (0:Fin 2) (f:=v))
    have vl : L∈S := Submodule.subset_span (Set.mem_range_self (1:Fin 2) (f:=v))
    have contain : Submodule.span k (Set.range M.outputs)≤S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      obtain ⟨b,e⟩ := line j
      have sum : y i • M.outputs j=b • L+y j • M.outputs i := by
        simpa only [G,smul_eq_C_mul] using sub_eq_iff_eq_add.mp e
      have inside : y i • M.outputs j∈S := sum ▸ S.add_mem (S.smul_mem _ vl) (S.smul_mem _ vi)
      change M.outputs j∈S
      simpa only [smul_smul,inv_mul_cancel₀ hi,one_smul] using S.smul_mem (y i)⁻¹ inside
    have d := (Submodule.finrank_mono contain).trans (finrank_range_le_card (R:=k) v)
    rw [finrank_span_eq_card M.independent,Fintype.card_fin,Fintype.card_fin] at d
    omega
  have nonzero : ∃ j,G j≠0 := by
    by_contra! zero
    exact notLine 0 (fun j ↦ ⟨0,by simp [zero j]⟩)
  have val (x) (hx : x∈M.fiber y) (j) : eval x (M.outputs j)=y j := congrFun (show M.mapValue x=y from hx) j
  obtain ⟨L,prime,hom,div⟩ := surfaceFibre_primeFactor G quad (M.outputs i) (M.quadratic i) (y i) hi
    (M.fiber y) dim (fun j x hx ↦ by simp [G,val x hx,mul_comm]) (fun x hx ↦ val x hx i) nonzero
  have pos : 0<L.totalDegree := by
    by_contra! hz
    have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)
    have c : L.coeff 0≠0 := fun z ↦ prime.ne_zero (by rw [eq,z,map_zero])
    exact prime.not_isUnit (eq ▸ (isUnit_iff_ne_zero.mpr c).map C)
  have one : L.totalDegree=1 := by
    by_contra other
    apply notLine L
    intro j
    by_cases zero : G j=0
    · exact ⟨0,by simp [zero]⟩
    obtain ⟨T,eq⟩ := div j
    have nz : T≠0 := fun z ↦ zero (by rw [eq,z,mul_zero])
    have d := (quad j).totalDegree_le
    rw [eq,totalDegree_mul_of_isDomain prime.ne_zero nz] at d
    have ct := totalDegree_eq_zero_iff_eq_C.mp (show T.totalDegree=0 by omega)
    exact ⟨T.coeff 0,eq.trans (by rw [smul_eq_C_mul,←ct,mul_comm])⟩
  exact ⟨i,L,hi,prime,one ▸ hom,div⟩

theorem quaternarySurfaceFibre_linearFactor (M : NormalForms k 4 5) (y : Vec k 5) (ny : y≠0)
    (dim : 2≤affineDim (M.fiber y)) :
    ∃ (i : Fin 5) (L : Poly k 4), y i≠0 ∧ Prime L ∧ L.IsHomogeneous 1 ∧
      ∀ j,L∣C (y i)*M.outputs j-C (y j)*M.outputs i :=
  quaternarySurfaceFibre_linearFactor_of_three (by decide) M y ny dim

end DimensionGrowth
