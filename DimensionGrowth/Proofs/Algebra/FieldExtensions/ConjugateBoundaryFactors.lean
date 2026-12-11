/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.RepeatedBoundaryDimension
import Mathlib.Algebra.Module.Submodule.Union

/-! Nonvanishing on rational hyperplanes in the squarefree three-factor
case. A rational vector on either member of a conjugate pair belongs
to their intersection. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {K : Type} [Field K] {n : ℕ}

/-- Two conjugate geometric planes have exactly the same ground-field
vectors, including when neither plane descends. -/
theorem planeFieldPoints_conjugate (U V : Submodule (Alg K) (Vec (Alg K) n))
    (σ : Alg K ≃ₐ[K] Alg K)
    (conj : extendVec (n := n) σ.toRingHom '' (U : Set _) = (V : Set _)) :
    planeFieldPoints K U = planeFieldPoints K V := by
  ext x
  let z := extendVec (algebraMap K (Alg K)) x
  have fixed : extendVec σ.toRingHom z = z := funext fun j ↦ σ.commutes (x j)
  change z ∈ (U : Set _) ↔ z ∈ (V : Set _)
  rw [← conj]
  constructor
  · exact fun hx ↦ ⟨z,hx,fixed⟩
  · rintro ⟨t,ht,eq⟩
    have tz : t = z := funext fun j ↦ σ.injective (congrFun (eq.trans fixed.symm) j)
    exact tz ▸ ht

/-- Suppose the zero set of a rational boundary cubic is contained in
one rational hyperplane and two distinct conjugate geometric hyperplanes.
On any other rational hyperplane of the same dimension it has a
nonzero value at an actual ground-field vector. -/
theorem conjugateBoundary_nonzero_on_rationalPlane [Infinite K] (F : Poly K n)
    (P W : Submodule K (Vec K n)) (U V : Submodule (Alg K) (Vec (Alg K) n))
    (pw : P ≠ W) (uv : U ≠ V) (rW : finrank K P = finrank K W)
    (rU : finrank K P = finrank (Alg K) U) (rV : finrank K P = finrank (Alg K) V)
    (σ : Alg K ≃ₐ[K] Alg K) (conj : extendVec (n := n) σ.toRingHom '' (U : Set _) = (V : Set _))
    (factors : ∀ x ∈ P, eval x F = 0 →
      x ∈ W ∨ extendVec (algebraMap K (Alg K)) x ∈ U ∨ extendVec (algebraMap K (Alg K)) x ∈ V) :
    ∃ x ∈ P, eval x F ≠ 0 := by
  have eq := planeFieldPoints_conjugate U V σ conj
  have infle (T : Submodule (Alg K) (Vec (Alg K) n)) (sub : P ≤ planeFieldPoints K T) :
      baseSpace P ≤ T := Submodule.span_le.mpr fun _ ⟨x,hx,e⟩ ↦ e ▸ sub hx
  have a : W.comap P.subtype ≠ ⊤ :=
    fun h ↦ pw (Submodule.eq_of_le_of_finrank_eq (Submodule.comap_subtype_eq_top.mp h) rW)
  have b : (planeFieldPoints K U).comap P.subtype ≠ ⊤ := by
    intro h
    have incl := Submodule.comap_subtype_eq_top.mp h
    have left := Submodule.eq_of_le_of_finrank_eq (infle U incl) ((baseSpace_finrank P).trans rU)
    have right := Submodule.eq_of_le_of_finrank_eq (infle V (eq ▸ incl)) ((baseSpace_finrank P).trans rV)
    exact uv (left.symm.trans right)
  let C : Bool → Submodule K P := fun t ↦ if t then W.comap P.subtype else (planeFieldPoints K U).comap P.subtype
  obtain ⟨x,avoid⟩ := Submodule.exists_forall_notMem_of_forall_ne_top C (fun t ↦ by
    cases t <;> first | exact b | exact a)
  have aw : x.val ∉ W := avoid true
  have au : x.val ∉ planeFieldPoints K U := avoid false
  exact ⟨x,x.property,fun zero ↦ (factors x.val x.property zero).elim aw
    (fun h ↦ h.elim au (show x.val ∉ planeFieldPoints K V from eq ▸ au))⟩

/-- In the split squarefree case index the three pairwise intersections
by the omitted factor. If the radicals of members 0 and 1 form an
actual Galois orbit of size two, every automorphism fixes the remaining
index and some automorphism exchanges the first two. -/
theorem threeBoundary_radical_orbit (R : Fin 3 → Submodule (Alg K) (Vec (Alg K) n))
    (π : (Alg K ≃ₐ[K] Alg K) → Equiv.Perm (Fin 3))
    (covariant : ∀ σ i, geometricPlaneAction n σ (R i) = R (π σ i))
    (distinct : R 0 ≠ R 1)
    (orbit : ∀ σ : Alg K ≃ₐ[K] Alg K, extendVec (n := n) σ.toRingHom '' (R 0 : Set _) = (R 0 : Set _) ∨
      extendVec (n := n) σ.toRingHom '' (R 0 : Set _) = (R 1 : Set _))
    (swaps : ∃ σ : Alg K ≃ₐ[K] Alg K, extendVec (n := n) σ.toRingHom '' (R 0 : Set _) = (R 1 : Set _)) :
    (∀ σ, π σ 2 = 2) ∧ ∃ σ, π σ 0 = 1 ∧ π σ 1 = 0 := by
  classical
  have pair := conjugatePlanes_action _ _ distinct orbit swaps
  obtain ⟨τ,ht⟩ := swaps
  have switched : geometricPlaneAction n τ (R 0) = R 1 := SetLike.coe_injective ht
  let A := Finset.univ.filter (fun i ↦ R i = R 0)
  let B := Finset.univ.filter (fun i ↦ R i = R 1)
  have inA (i) : i ∈ A ↔ R i = R 0 := by simp [A]
  have inB (i) : i ∈ B ↔ R i = R 1 := by simp [B]
  have equiv (i) : π τ i ∈ B ↔ i ∈ A := by
    rw [inB,inA,← covariant,← switched]
    exact (geometricPlaneAction n τ).injective.eq_iff
  have card : A.card = B.card := Finset.card_bij (fun i _ ↦ π τ i)
    (fun i hi ↦ (equiv i).mpr hi) (fun _ _ _ _ eq ↦ (π τ).injective eq) (fun j hj ↦ by
      obtain ⟨i,rfl⟩ := (π τ).surjective j
      exact ⟨i,(equiv i).mp hj,rfl⟩)
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun i ha hb ↦
    distinct (((inA i).mp ha).symm.trans ((inB i).mp hb))
  have small : (A ∪ B).card ≤ 3 := (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by decide)
  rw [Finset.card_union_of_disjoint dis] at small
  have uniqueA (i) (eq : R i = R 0) : i = 0 :=
    Finset.card_le_one_iff.mp (show A.card ≤ 1 by omega) ((inA i).mpr eq) ((inA 0).mpr rfl)
  have uniqueB (i) (eq : R i = R 1) : i = 1 :=
    Finset.card_le_one_iff.mp (show B.card ≤ 1 by omega) ((inB i).mpr eq) ((inB 1).mpr rfl)
  have ends (σ) : (π σ 0 = 0 ∧ π σ 1 = 1) ∨ (π σ 0 = 1 ∧ π σ 1 = 0) := by
    rcases pair σ with ⟨u,v⟩ | ⟨u,v⟩
    · exact Or.inl ⟨uniqueA _ ((covariant σ 0).symm.trans u),uniqueB _ ((covariant σ 1).symm.trans v)⟩
    · exact Or.inr ⟨uniqueB _ ((covariant σ 0).symm.trans u),uniqueA _ ((covariant σ 1).symm.trans v)⟩
  constructor
  · intro σ
    have n0 := (π σ).injective.ne (by decide : (2:Fin 3) ≠ 0)
    have n1 := (π σ).injective.ne (by decide : (2:Fin 3) ≠ 1)
    rcases ends σ with ⟨u,v⟩ | ⟨u,v⟩ <;> rw [u] at n0 <;> rw [v] at n1 <;> omega
  · refine ⟨τ,?_⟩
    rcases ends τ with ⟨u,_⟩ | h
    · exact (distinct ((covariant τ 0 ▸ switched) ▸ congrArg R u).symm).elim
    · exact h

end DimensionGrowth
