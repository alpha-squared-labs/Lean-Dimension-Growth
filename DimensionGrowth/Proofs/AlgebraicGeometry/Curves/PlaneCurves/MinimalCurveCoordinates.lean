/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.AmbientCubicCurveDegree
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveCoordinateChange
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientInnerProjectionDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Quadrics of a nondegenerate integral curve of minimal degree in
coordinates at independent actual points of the curve. Its second
Hilbert function determines the products involving the two pencil
coordinates. Associativity removes all spurious coefficients. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

namespace MinimalCurve

variable {k : Type} [Field k] {m : ℕ}

/-- A spanning cone admits a linear frame in which every coordinate
axis point belongs to it. -/
theorem coordinatePointFrame {n : ℕ} {S : Set (Vec k n)} (span : Submodule.span k S=⊤) :
    ∃ E : Vec k n ≃ₗ[k] Vec k n, ∀ i, E (Pi.single i 1)∈S := by
  classical
  obtain ⟨v,inside,_,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq k S
  have size : finrank k (Submodule.span k S)=n := by rw [span,finrank_top,finrank_fin_fun]
  let a := finCongr size.symm
  let w := v ∘ a
  let b := basisOfLinearIndependentOfCardEqFinrank' w (ind.comp a a.injective)
    ((Fintype.card_fin _).trans (finrank_fin_fun k).symm)
  refine ⟨b.equivFun.symm,fun i ↦ ?_⟩
  have eq : b.equivFun.symm (Pi.single i 1)=b i := by
    apply b.equivFun.injective
    rw [b.equivFun.apply_symm_apply]
    funext j
    simp [Pi.single_apply,eq_comm]
  rw [eq]
  simpa only [b,coe_basisOfLinearIndependentOfCardEqFinrank'] using (show w i∈S from inside (a i))

/-- In axis coordinates the rank of a pencil times all nonpivot
coordinates is `m`, in addition to the `m+1` independent squares.
At the minimal quadratic Hilbert value these span the whole piece. -/
theorem quadraticStarBasis (I : Ideal (Poly k (m+1))) [I.IsPrime]
    (axes : ∀ i : Fin (m+1), Pi.single i 1∈zeroLocus k I) (size : hilbertFunction I 2=2*m+1) :
    let q := Ideal.Quotient.mkₐ k I
    let z (i) := q (X i)
    ∀ i j : Fin m, i≠j → ∃ f : Vec k m, z i.succ*z j.succ=z 0*(∑ l, f l • z l.succ) := by
  classical
  intro q z
  let R := Poly k (m+1) ⧸ I
  let V := (homogeneousSubmodule (Fin (m+1)) k 2).map q.toLinearMap
  let ev (i : Fin (m+1)) : R →ₐ[k] k := Ideal.Quotient.liftₐ I (aeval (Pi.single i (1:k))) (fun f hf ↦ axes i f hf)
  have ez (i j : Fin (m+1)) : ev i (z j) = if j=i then 1 else 0 := by
    change aeval (Pi.single i (1:k)) (X j)=_
    simp [Pi.single_apply]
  have nz0 : z 0≠0 := fun h ↦ one_ne_zero ((by simpa using ez 0 0 : ev 0 (z 0)=1).symm.trans ((congrArg (ev 0) h).trans (map_zero _)))
  let v (i j : Fin (m+1)) : V := ⟨z i*z j,X i*X j,(isHomogeneous_X k i).mul (isHomogeneous_X k j),map_mul q _ _⟩
  let u : Fin (m+1) ⊕ Fin m → V := Sum.elim (fun i ↦ v i i) (fun j ↦ v 0 j.succ)
  have exp (c : Fin (m+1) ⊕ Fin m → k) :
      ((∑ i, c i • u i : V) : R) = ∑ l, c (.inl l) • (z l*z l) + z 0*(∑ l : Fin m,c (.inr l) • z l.succ) := by
    simp only [Fintype.sum_sum_type,Submodule.coe_add,Submodule.coe_sum,Submodule.coe_smul_of_tower,u,
      Sum.elim_inl,Sum.elim_inr,v,Finset.mul_sum,mul_smul_comm]
  have atAxis (c : Fin (m+1) ⊕ Fin m → k) (i) : ev i (((∑ j, c j • u j : V) : R))=c (.inl i) := by
    rw [exp]
    simp only [map_add,map_sum,map_smul,map_mul,ez,smul_eq_mul]
    by_cases eq : i=0
    · subst i; simp [Fin.succ_ne_zero]
    · simp [Ne.symm eq]
  have ind : LinearIndependent k u := by
    apply Fintype.linearIndependent_iff.mpr
    intro c zero
    have zvec : ((∑ i,c i • u i : V):R)=0 := congrArg Subtype.val zero
    have left (i) : c (.inl i)=0 := (atAxis c i).symm.trans ((congrArg (ev i) zvec).trans (map_zero _))
    have tail : ∑ j : Fin m,c (.inr j) • z j.succ=0 := by
      rw [exp] at zvec
      simp only [left,zero_smul,Finset.sum_const_zero,zero_add] at zvec
      exact (mul_eq_zero.mp zvec).resolve_left nz0
    intro i
    cases i with
    | inl i => exact left i
    | inr i =>
      have evaluate := congrArg (ev i.succ) tail
      simpa only [map_sum,map_smul,ez,smul_eq_mul,mul_ite,mul_one,mul_zero,Fin.succ_inj,Finset.sum_ite_eq',Finset.mem_univ,ite_true,map_zero] using evaluate
  have card : Fintype.card (Fin (m+1) ⊕ Fin m) = finrank k V := by
    change _ = hilbertFunction I 2
    simp [size]; omega
  let _ : Module.Finite k V := Module.Finite.map _ _
  let b := basisOfLinearIndependentOfCardEqFinrank' u ind card
  intro i j diff
  let x := v i.succ j.succ
  let c := b.repr x
  have decomp : ∑ h, c h • u h=x := by simpa only [b,coe_basisOfLinearIndependentOfCardEqFinrank'] using b.sum_repr x
  have zeros (l) : c (.inl l)=0 := by
    rw [←atAxis c l,decomp]
    change ev l (z i.succ*z j.succ)=0
    rw [map_mul,ez,ez]
    by_cases yes : i.succ=l
    · subst l; simp [Ne.symm diff]
    · simp [yes]
  have eq := congrArg Subtype.val decomp
  rw [exp] at eq
  simp only [zeros,zero_smul,Finset.sum_const_zero,zero_add] at eq
  exact ⟨fun l ↦ c (.inr l),eq.symm⟩

/-- In each cross product only the two indicated star coefficients may
survive. Multiply the two expressions for a triple product by the third
coordinate, cancel the nonzero pivot and evaluate at the third axis. -/
theorem multiplicationPencil (I : Ideal (Poly k (m+1))) [I.IsPrime]
    (axes : ∀ i : Fin (m+1), Pi.single i 1∈zeroLocus k I) (size : hilbertFunction I 2=2*m+1) :
    let q := Ideal.Quotient.mkₐ k I
    let z (i) := q (X i)
    ∀ i j : Fin m, i≠j → ∃ a b : k,
      z i.succ*z j.succ=z 0*(a • z i.succ+b • z j.succ) := by
  classical
  intro q z
  let R := Poly k (m+1) ⧸ I
  let ev (i : Fin (m+1)) : R →ₐ[k] k := Ideal.Quotient.liftₐ I (aeval (Pi.single i (1:k))) (fun f hf ↦ axes i f hf)
  have ez (i j : Fin (m+1)) : ev i (z j) = if j=i then 1 else 0 := by change aeval (Pi.single i (1:k)) (X j)=_; simp [Pi.single_apply]
  have nz0 : z 0≠0 := fun h ↦ one_ne_zero ((by simpa using ez 0 0 : ev 0 (z 0)=1).symm.trans ((congrArg (ev 0) h).trans (map_zero _)))
  intro i j diff
  obtain ⟨c,rel⟩ := quadraticStarBasis I axes size i j diff
  have vanish (l : Fin m) (li : l≠i) (lj : l≠j) : c l=0 := by
    obtain ⟨b,other⟩ := quadraticStarBasis I axes size j l lj.symm
    change z j.succ*z l.succ = z 0*(∑ t,b t • z t.succ) at other
    change z i.succ*z j.succ = z 0*(∑ t,c t • z t.succ) at rel
    have eq : (∑ t,c t • z t.succ)*z l.succ=z i.succ*(∑ t,b t • z t.succ) := by
      apply mul_left_cancel₀ nz0
      calc
        _ = (z i.succ*z j.succ)*z l.succ := by rw [rel,mul_assoc]
        _ = _ := by rw [mul_assoc,other]; ring
    have val := congrArg (ev l.succ) eq
    simp only [map_sum,map_smul,map_mul,ez,smul_eq_mul,mul_ite,mul_one,mul_zero,Fin.succ_inj,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,li.symm,ite_false,zero_mul] at val
    simpa using val
  have sum : ∑ t,c t • z t.succ=c i • z i.succ+c j • z j.succ := by
    rw [←Finset.sum_subset (show ({i,j}:Finset (Fin m))⊆Finset.univ from Finset.subset_univ _) (fun l _ h ↦ by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h; rw [vanish l h.1 h.2,zero_smul])]
    simp [diff]
  exact ⟨c i,c j,sum ▸ rel⟩

end MinimalCurve
end DimensionGrowth
