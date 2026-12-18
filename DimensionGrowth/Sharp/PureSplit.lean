/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.QuarticLinearTest
public import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}
variable {g : ι → Vec k n}


theorem lowerTail (P : Poly k n) (pos : 0 < P.totalDegree) :
    (P - homogeneousComponent P.totalDegree P).totalDegree < P.totalDegree := by
  apply lt_of_le_of_lt _ (Nat.sub_lt pos (show 0 < 1 by decide))
  apply Finset.sup_le
  intro a ha
  change a.degree ≤ P.totalDegree - 1
  rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_sub,coeff_homogeneousComponent] at ha
  split at ha
  · exact (ha (sub_self _)).elim
  next ne =>
    rw [sub_zero] at ha
    have le : a.degree ≤ P.totalDegree := le_totalDegree (MvPolynomial.mem_support_iff.mpr ha)
    omega

theorem topProduct {F P Q : Poly k n} {d : ℕ} (hom : F.IsHomogeneous d)
    (fac : F=P*Q) (dp : 0 < P.totalDegree) (dq : 0 < Q.totalDegree)
    (size : P.totalDegree + Q.totalDegree = d) :
    F = homogeneousComponent P.totalDegree P * homogeneousComponent Q.totalDegree Q := by
  let R := homogeneousComponent P.totalDegree P
  let S := homogeneousComponent Q.totalDegree Q
  have hr : R.IsHomogeneous P.totalDegree := homogeneousComponent_mem _ _
  have hs : S.IsHomogeneous Q.totalDegree := homogeneousComponent_mem _ _
  have pure : (R*S).IsHomogeneous d := size ▸ hr.mul hs
  have low : (F-R*S).totalDegree < d := by
    rw [fac,show P*Q-R*S=(P-R)*Q+R*(Q-S) by ring]
    apply lt_of_le_of_lt (totalDegree_add ..)
    apply max_lt
    · refine lt_of_le_of_lt (totalDegree_mul ..) ?_
      exact (Nat.add_lt_add_right (lowerTail P dp) Q.totalDegree).trans_eq size
    · refine lt_of_le_of_lt (totalDegree_mul ..) ?_
      exact (Nat.add_lt_add_of_le_of_lt hr.totalDegree_le (lowerTail Q dq)).trans_eq size
  have z := homogeneousComponent_eq_zero _ _ low
  rw [map_sub,homogeneousComponent_eq_self hom,homogeneousComponent_eq_self pure,sub_eq_zero] at z
  exact z

theorem splitPure {F : Poly k n} {d : ℕ} (hom : F.IsHomogeneous d) (nz : F ≠ 0)
    (degree : 0 < d) (red : ¬Irreducible F) :
    ∃ (a b : ℕ) (P Q : Poly k n), 0 < a ∧ 0 < b ∧ a+b=d ∧ P.IsHomogeneous a ∧
      Q.IsHomogeneous b ∧ F=P*Q := by
  have deg := hom.totalDegree nz
  have nu : ¬IsUnit F := fun unit ↦ by have := unitDegree unit;omega
  obtain ⟨P,Q,eq,np,nq⟩ : ∃ P Q,F=P*Q ∧ ¬IsUnit P ∧ ¬IsUnit Q := by
    by_contra! reg
    exact red ⟨nu,fun f g e ↦ or_iff_not_imp_left.mpr (reg f g e)⟩
  have prod : P*Q≠0 := eq ▸ nz
  have pos {R : Poly k n} (ne : R ≠ 0) (nonunit : ¬ IsUnit R) : 0 < R.totalDegree := by
    apply Nat.pos_of_ne_zero
    intro zero
    obtain ⟨c,e⟩ : ∃ c : k,R=C c := ⟨_,totalDegree_eq_zero_iff_eq_C.mp zero⟩
    have nc : c≠0 := by rintro rfl; exact ne (e.trans C_0)
    exact nonunit (e ▸ (isUnit_iff_ne_zero.mpr nc).map (C : k →+* Poly k n))
  have dp := pos (left_ne_zero_of_mul prod) np
  have dq := pos (right_ne_zero_of_mul prod) nq
  rw [eq,totalDegree_mul_of_isDomain (left_ne_zero_of_mul prod) (right_ne_zero_of_mul prod)] at deg
  exact ⟨_,_,_,_,dp,dq,deg,homogeneousComponent_mem _ _,homogeneousComponent_mem _ _,topProduct hom eq dp dq deg⟩

def noLin (F : Poly k n) := ∀ a : Vec k n, a ≠ 0 → ¬ linForm a ∣ F

theorem higherFactor {F P : Poly k n} {d : ℕ} (nl : noLin F) (nz : F ≠ 0)
    (hom : P.IsHomogeneous d) (pos : 0 < d) (dvd : P ∣ F) : 2 ≤ d := by
  by_contra! small
  obtain rfl : d = 1 := by omega
  obtain ⟨a,rfl⟩ := homogeneous_one hom
  apply nl a _ dvd
  rintro rfl
  simp [linForm,nz] at dvd

theorem irreducibleQuad {F : Poly k n} (hom : F.IsHomogeneous 2) (nz : F ≠ 0)
    (nl : noLin F) : Irreducible F := by
  by_contra fail
  obtain ⟨a,b,P,Q,ha,hb,eq,hp,_,fac⟩ := splitPure hom nz (by decide) fail
  have := higherFactor nl nz hp ha ⟨Q,fac⟩
  omega

theorem quarticSplit {F : Poly k n} (hom : F.IsHomogeneous 4) (nz : F ≠ 0)
    (nl : noLin F) (red : ¬Irreducible F) :
    ∃ P Q : Poly k n, F=P*Q ∧ P.IsHomogeneous 2 ∧ Q.IsHomogeneous 2 ∧ Irreducible P ∧ Irreducible Q := by
  obtain ⟨a,b,P,Q,ha,hb,eq,hp,hq,fac⟩ := splitPure hom nz (by decide) red
  have p : P ∣ F := ⟨Q,fac⟩
  have q : Q ∣ F := ⟨P,fac.trans (mul_comm ..)⟩
  have := higherFactor nl nz hp ha p
  have := higherFactor nl nz hq hb q
  obtain rfl : a = 2 := by omega
  obtain rfl : b = 2 := by omega
  exact ⟨P,Q,fac,hp,hq,irreducibleQuad hp (ne_zero_of_dvd_ne_zero nz p)
    (fun u hu dvd ↦ nl u hu (dvd.trans p)),irreducibleQuad hq (ne_zero_of_dvd_ne_zero nz q)
    (fun u hu dvd ↦ nl u hu (dvd.trans q))⟩

end DimensionGrowth.SharpTest

