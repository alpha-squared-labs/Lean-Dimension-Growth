/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.DiagonalIntersection
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.RingTheory.FiniteType.PointSeparation

/-! The coordinate ring of the product of two affine cones in disjoint
coordinate blocks. Closed points of a finite-type domain over an algebraically
closed field separate the coefficients of nonzero tensors. -/

public noncomputable section
open MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth

variable {k : Type*} [Field k] {n m : ℕ}

@[expose] def coneProductIdeal (P : Ideal (Poly k n)) (Q : Ideal (Poly k m)) : Ideal (Poly k (n+m)) :=
  P.map (rename (Fin.castAdd m : Fin n → _)) ⊔ Q.map (rename (Fin.natAdd n : Fin m → _))

abbrev coneRing (P : Ideal (Poly k n)) := Poly k n ⧸ P

private def blockMap {l : ℕ} (P : Ideal (Poly k n)) (J : Ideal (Poly k l)) (j : Fin n → Fin l)
    (h : P.map (rename j) ≤ J) : coneRing P →ₐ[k] coneRing J :=
  Ideal.Quotient.liftₐ P ((Ideal.Quotient.mkₐ k J).comp (rename j))
    (fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (h (Ideal.mem_map_of_mem _ hp)))

private def joinPure (P : Ideal (Poly k n)) (Q : Ideal (Poly k m)) :
    coneRing P ⊗[k] coneRing Q →ₐ[k] coneRing (coneProductIdeal P Q) :=
  Algebra.TensorProduct.lift (blockMap P _ (Fin.castAdd m) le_sup_left)
    (blockMap Q _ (Fin.natAdd n) le_sup_right) (fun _ _ ↦ Commute.all ..)

private theorem joinPure_mk (P : Ideal (Poly k n)) (Q : Ideal (Poly k m))
    (f : Poly k n) (g : Poly k m) :
    joinPure P Q (Ideal.Quotient.mk P f ⊗ₜ[k] Ideal.Quotient.mk Q g) =
      Ideal.Quotient.mk (coneProductIdeal P Q) (rename (Fin.castAdd m) f * rename (Fin.natAdd n) g) := by
  rw [joinPure,Algebra.TensorProduct.lift_tmul,map_mul]; rfl

/-- Multiplication of the two coordinate blocks identifies the tensor
product of their coordinate rings with the homogeneous product quotient. -/
def coneProductEquiv (P : Ideal (Poly k n)) (Q : Ideal (Poly k m)) :
    coneRing P ⊗[k] coneRing Q ≃ₐ[k] coneRing (coneProductIdeal P Q) := by
  let J := coneProductIdeal P Q
  let L : Poly k n →ₐ[k] coneRing P ⊗[k] coneRing Q :=
    Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ k P)
  let R : Poly k m →ₐ[k] coneRing P ⊗[k] coneRing Q :=
    Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ k Q)
  let u := aeval (R := k) (Fin.append (fun i ↦ L (X i)) (fun j ↦ R (X j)))
  have onLeft : u.comp (rename (Fin.castAdd m)) = L := by ext; simp [u]
  have onRight : u.comp (rename (Fin.natAdd n)) = R := by ext; simp [u,-Fin.natAdd_eq_addNat]
  have kills : J ≤ RingHom.ker u.toRingHom := by
    apply sup_le <;> apply Ideal.map_le_iff_le_comap.mpr
    · intro f hf
      exact (DFunLike.congr_fun onLeft f).trans (by
        change Algebra.TensorProduct.includeLeft (R := k) (S := k) (Ideal.Quotient.mk P f) = _
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf,map_zero])
    · intro g hg
      exact (DFunLike.congr_fun onRight g).trans (by
        change Algebra.TensorProduct.includeRight (R := k) (Ideal.Quotient.mk Q g) = _
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg,map_zero])
  let inv := Ideal.Quotient.liftₐ J u (fun _ h ↦ kills h)
  refine AlgEquiv.ofAlgHom (joinPure P Q) inv ?_ ?_
  · apply Ideal.Quotient.algHom_ext k
    ext i
    cases i using Fin.addCases with
    | left i =>
      change joinPure P Q (u (X (i.castAdd m))) = Ideal.Quotient.mk J _
      simp only [u,aeval_X,Fin.append_left]
      simpa only [L,AlgHom.comp_apply,Algebra.TensorProduct.includeLeft_apply,
        Ideal.Quotient.mkₐ_eq_mk,J,map_one,rename_X,mul_one] using joinPure_mk P Q (X i) 1
    | right i =>
      change joinPure P Q (u (X (i.natAdd n))) = Ideal.Quotient.mk J _
      simp only [u,aeval_X,Fin.append_right]
      simpa only [R,AlgHom.comp_apply,Algebra.TensorProduct.includeRight_apply,
        Ideal.Quotient.mkₐ_eq_mk,J,map_one,rename_X,one_mul] using joinPure_mk P Q 1 (X i)
  · apply AlgHom.toLinearMap_injective
    apply TensorProduct.ext'
    intro a b
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective b
    simp only [AlgHom.toLinearMap_apply,AlgHom.comp_apply,AlgHom.id_apply]
    rw [joinPure_mk]
    change u (_ * _) = _
    rw [map_mul,show u (rename _ f) = L f from DFunLike.congr_fun onLeft f,
      show u (rename _ g) = R g from DFunLike.congr_fun onRight g]
    simp [L,R]

theorem coneProductEquiv_tmul (P : Ideal (Poly k n)) (Q : Ideal (Poly k m))
    (f : Poly k n) (g : Poly k m) :
    coneProductEquiv P Q (Ideal.Quotient.mk P f ⊗ₜ[k] Ideal.Quotient.mk Q g) =
      Ideal.Quotient.mk (coneProductIdeal P Q) (rename (Fin.castAdd m) f * rename (Fin.natAdd n) g) :=
  joinPure_mk P Q f g

/-- Two nonzero tensors admit a common specialization of the first factor
at which both remain nonzero. -/
theorem finiteType_tensor_noZeroDivisors (k A B : Type*) [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [IsDomain B] [Algebra k B] : NoZeroDivisors (A ⊗[k] B) := by
  classical
  let a := Module.Free.chooseBasis k A
  let b := Module.Free.chooseBasis k B
  let c (j) : A ⊗[k] B →ₗ[k] A := (TensorProduct.rid k A).toLinearMap.comp ((b.coord j).lTensor A)
  have coordinate (z : A ⊗[k] B) (i j) :
      (a.tensorProduct b).repr z (i,j) = a.repr (c j z) i := by
    induction z with
    | tmul x y => simp [c,Module.Basis.tensorProduct_repr_tmul_apply,Module.Basis.coord_apply]
    | add x y hx hy => simp [hx,hy]
  have detect (z : A ⊗[k] B) (nz : z ≠ 0) : ∃ j, c j z ≠ 0 := by
    by_contra! h
    apply nz
    apply (a.tensorProduct b).repr.injective
    ext ⟨i,j⟩
    simp [coordinate,h]
  let specialize (φ : A →ₐ[k] k) : A ⊗[k] B →ₐ[k] B :=
    (Algebra.TensorProduct.lid k B).toAlgHom.comp (Algebra.TensorProduct.map φ (AlgHom.id k B))
  have value (φ : A →ₐ[k] k) (j) (z : A ⊗[k] B) : b.coord j (specialize φ z) = φ (c j z) := by
    induction z with
    | tmul x y => simp [specialize,c,Module.Basis.coord_apply,mul_comm]
    | add x y hx hy => simp only [map_add,hx,hy]
  constructor
  intro x y h
  by_contra! nz
  obtain ⟨i,hi⟩ := detect x nz.1
  obtain ⟨j,hj⟩ := detect y nz.2
  obtain ⟨φ,hφ⟩ := TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k := k) (K := k) (mul_ne_zero hi hj)
  rw [map_mul] at hφ
  have hx : specialize φ x ≠ 0 := fun he ↦ left_ne_zero_of_mul hφ (by rw [← value,he,map_zero])
  have hy : specialize φ y ≠ 0 := fun he ↦ right_ne_zero_of_mul hφ (by rw [← value,he,map_zero])
  exact mul_ne_zero hx hy (by rw [← map_mul,h,map_zero])

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

private theorem renameIdeal_homogeneous {l : ℕ} (j : Fin n → Fin l) (P : Ideal (Poly k n))
    (h : ∀ p ∈ P, ∀ t : ℕ, homogeneousComponent t p ∈ P) :
    (P.map (rename j)).IsHomogeneous (homogeneousSubmodule (Fin l) k) := by
  let S := {p : Poly k n | p ∈ P ∧ ∃ t, p.IsHomogeneous t}
  have eq : P = Ideal.span S := by
    refine le_antisymm ?_ (Ideal.span_le.mpr fun _ hs ↦ hs.1)
    intro f hf
    rw [← sum_homogeneousComponent f]
    exact Ideal.sum_mem _ fun t _ ↦ Ideal.subset_span ⟨h f hf t,t,homogeneousComponent_mem t f⟩
  rw [eq,Ideal.map_span]
  apply Ideal.homogeneous_span
  rintro _ ⟨f,⟨_,d,hd⟩,rfl⟩
  exact ⟨d,hd.rename_isHomogeneous⟩

/-- Over an algebraically closed field the product of the two affine
cones defines an integral projective ideal for the total grading. -/
theorem coneProduct_projective [IsAlgClosed k] {P : Ideal (Poly k n)} {Q : Ideal (Poly k m)}
    (hp : IsProjectiveIdeal P) (hq : IsProjectiveIdeal Q) : IsProjectiveIdeal (coneProductIdeal P Q) := by
  let : P.IsPrime := hp.2.1
  let : Q.IsPrime := hq.2.1
  let : NoZeroDivisors (coneRing P ⊗[k] coneRing Q) := finiteType_tensor_noZeroDivisors k _ _
  let : Nontrivial (coneRing P ⊗[k] coneRing Q) :=
    (Algebra.TensorProduct.includeLeft_injective (A := coneRing P) (S := k) (algebraMap k (coneRing Q)).injective).nontrivial
  let : IsDomain (coneRing P ⊗[k] coneRing Q) := NoZeroDivisors.to_isDomain (coneRing P ⊗[k] coneRing Q)
  let : IsDomain (coneRing (coneProductIdeal P Q)) := (coneProductEquiv P Q).toMulEquiv.symm.isDomain (coneRing P ⊗[k] coneRing Q)
  have hom := (renameIdeal_homogeneous (Fin.castAdd m) P hp.1).sup (renameIdeal_homogeneous (Fin.natAdd n) Q hq.1)
  refine ⟨fun _ hf t ↦ homogeneousComponent_mem_of_mem hom hf t,(Ideal.Quotient.isDomain_iff_prime _).mp inferInstance,?_⟩
  obtain ⟨i,hi⟩ := hp.2.2
  refine ⟨i.castAdd m,fun hv ↦ hi (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  apply (Algebra.TensorProduct.includeLeft_injective (A := coneRing P) (S := k) (algebraMap k (coneRing Q)).injective)
  apply (coneProductEquiv P Q).injective
  rw [map_zero,map_zero]
  have eq := coneProductEquiv_tmul P Q (X i) 1
  simpa [Ideal.Quotient.eq_zero_iff_mem.mpr hv] using eq

end DimensionGrowth
