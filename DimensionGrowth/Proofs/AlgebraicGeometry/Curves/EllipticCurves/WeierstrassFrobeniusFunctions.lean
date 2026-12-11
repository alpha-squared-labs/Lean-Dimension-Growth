/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.WeierstrassPoleFiltration
import Mathlib.Tactic

/-! A dimension count produces the first Frobenius relation. Taking
Frobenius powers of its coefficients gives a nonzero auxiliary function
because the pole orders of the second family are distinct modulo `r`. -/

@[expose] public noncomputable section
open Polynomial WeierstrassCurve
open scoped Polynomial.Bivariate Classical
namespace DimensionGrowth.WeierstrassPole

variable {k : Type*} [Field k] (W : WeierstrassCurve.Affine k)

/-- Coefficients of the two polynomials in `p(x)+q(x)y` up to degree `⌊D/2⌋`. -/
private def cut (D : ℕ) : W.CoordinateRing →ₗ[k] ((Fin 2 × Fin (D/2+1)) → k) :=
  LinearMap.pi fun i ↦ (Polynomial.lcoeff k i.2.val).comp
    (((Affine.CoordinateRing.basis W).coord i.1).restrictScalars k)

private theorem cut_separates {D : ℕ} (f : W.CoordinateRing) (hf : order W f ≤ D)
    (eq : cut W D f = 0) : f = 0 := by
  obtain ⟨p,q,rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq f
  have h := (Polynomial.natDegree_le_iff_degree_le.mp hf)
  change (Algebra.norm k[X] (p • (1 : W.CoordinateRing) + q • Affine.CoordinateRing.mk W Y)).degree ≤ _ at h
  rw [Affine.CoordinateRing.degree_norm_smul_basis] at h
  obtain ⟨hp,hq⟩ := max_le_iff.mp h
  have upper (a : k[X]) (ha : 2 • a.degree ≤ (D : WithBot ℕ)) (n : ℕ) (hn : D/2<n) :
      a.coeff n = 0 := by
    by_cases zero : a=0
    · simp [zero]
    rw [degree_eq_natDegree zero] at ha
    have : 2*a.natDegree ≤ D := WithBot.coe_le_coe.mp ha
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hq' : 2 • q.degree ≤ (D : WithBot ℕ) :=
    (le_add_of_nonneg_right (by decide : (0:WithBot ℕ) ≤ 3)).trans hq
  have coords (i : Fin 2) (n : Fin (D/2+1)) :
      ((((Affine.CoordinateRing.basis W).repr
        (p • (1 : W.CoordinateRing) + q • Affine.CoordinateRing.mk W Y)) i).coeff n.val) = 0 :=
    congrFun eq (i,n)
  rw [←Affine.CoordinateRing.basis_zero,←Affine.CoordinateRing.basis_one] at coords
  have pz : p = 0 := by
    ext n
    by_cases hn : n < D/2+1
    · simpa [-Affine.CoordinateRing.basis_zero,-Affine.CoordinateRing.basis_one,
        Finsupp.smul_apply,Module.Basis.repr_self_apply] using coords 0 ⟨n,hn⟩
    · simpa using upper p hp n (by omega)
  have qz : q = 0 := by
    ext n
    by_cases hn : n < D/2+1
    · simpa [-Affine.CoordinateRing.basis_zero,-Affine.CoordinateRing.basis_one,
        Finsupp.smul_apply,Module.Basis.repr_self_apply] using coords 1 ⟨n,hn⟩
    · simpa using upper q hq' n (by omega)
  simp [pz,qz]

private abbrev Mon (m : ℕ) := Fin m × Fin 2

private def column (a : ℕ) (c : Mon a → k) : W.CoordinateRing :=
  ∑ i, c i • monomial W a i

private theorem column_order_le (a : ℕ) (c : Mon a → k) :
    order W (column W a c) ≤ 2*a+1 :=
  order_sum_le W _ _ _ fun i _ ↦ (order_smul_le W ..).trans
    ((monomial_order W a i).le.trans (monomialOrder_le i))

private def relationMap (a b s : ℕ) :
    ((Mon b × Mon a) → k) →ₗ[k] W.CoordinateRing where
  toFun c := ∑ j : Mon b, column W a (fun i ↦ c (j,i)) * monomial W b j ^ s
  map_add' c d := by
    simp only [column,Pi.add_apply,add_smul,Finset.sum_add_distrib,add_mul]
  map_smul' t c := by
    simp only [column,Pi.smul_apply,smul_eq_mul, Finset.smul_sum,←smul_mul_assoc,smul_smul,RingHom.id_apply]

/-- Distinct monomial columns, not all zero, satisfying a relation with
the `s`-th powers of the second monomial family. -/
theorem exists_frobenius_relation (a b s : ℕ)
    (room : 2*((2*a+1+s*(2*b+1))/2+1) < (b*2)*(a*2)) :
    ∃ U : (Fin b × Fin 2) → W.CoordinateRing,
      (∃ j, U j ≠ 0) ∧ (∀ j, order W (U j) ≤ 2*a+1) ∧
      ∑ j, U j * monomial W b j ^ s = 0 := by
  let D := 2*a+1+s*(2*b+1)
  let L := (cut W D).comp (relationMap W a b s)
  obtain ⟨c,zero,nonzero⟩ : ∃ c, L c = 0 ∧ c ≠ 0 := by
    by_contra! all
    have inj : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr all)
    have le := LinearMap.finrank_le_finrank_of_injective inj
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin] at le
    exact (Nat.not_lt_of_ge le) room
  refine ⟨fun j ↦ column W a (fun i ↦ c (j,i)),?_,fun j ↦ column_order_le ..,?_⟩
  · by_contra! all
    apply nonzero
    funext ij
    exact Fintype.linearIndependent_iff.mp (monomial_independent W a) _ (all ij.1) ij.2
  · apply cut_separates W (D:=D) _ _ zero
    exact order_sum_le W _ _ _ fun j _ ↦ (order_mul_le ..).trans (Nat.add_le_add
      (column_order_le ..) (by rw [order_pow,monomial_order]; exact Nat.mul_le_mul_left _ (monomialOrder_le j)))

private theorem weight_sum_lt {ι : Type*} (S : Finset ι) (v : ι → W.CoordinateRing)
    (D : ℕ) (bound : ∀ i ∈ S, weight W (v i) < (D : WithBot ℕ)) :
    weight W (∑ i ∈ S, v i) < (D : WithBot ℕ) := by
  induction S using Finset.induction_on with
  | empty => simp [weight_zero]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (weight_add_le ..).trans_lt (max_lt (bound i (Finset.mem_insert_self ..))
      (ih (fun j hj ↦ bound j (Finset.mem_insert_of_mem hj))))

/-- The weights of the nonzero summands have distinct residues modulo
`r`; hence the second auxiliary function has a unique highest term. -/
theorem frobenius_sum_ne (b r : ℕ) (hr : 2*b+1 < r)
    (U : (Fin b × Fin 2) → W.CoordinateRing) (hne : ∃ j, U j ≠ 0) :
    (∑ j, U j ^ r * monomial W b j) ≠ 0 := by
  let v (j : Fin b × Fin 2) := U j ^ r * monomial W b j
  let S := Finset.univ.filter (fun j ↦ U j ≠ 0)
  have mem (j : Fin b × Fin 2) : j ∈ S ↔ U j ≠ 0 := by simp [S]
  have nz {j} (h : j ∈ S) : v j ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((mem _).mp h)) (monomial_ne W b j)
  have ord {j} (h : j ∈ S) : order W (v j) = r*order W (U j) + monomialOrder j := by
    rw [show v j = _ from rfl,order_mul W (pow_ne_zero _ ((mem _).mp h)) (monomial_ne W b j),
      order_pow,monomial_order]
  have residue {j} (h : j ∈ S) : order W (v j) % r = monomialOrder j := by
    rw [ord h,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ((monomialOrder_le j).trans_lt hr)]
  obtain ⟨j0,h0⟩ := hne
  obtain ⟨j,hj,maxj⟩ := S.exists_max_image (fun j ↦ order W (v j)) ⟨j0,(mem _).2 h0⟩
  have strict : weight W (∑ i ∈ Finset.univ.erase j, v i) < (order W (v j) : WithBot ℕ) := by
    apply weight_sum_lt
    intro i hi
    by_cases hiS : i ∈ S
    · rw [weight_of_ne W (nz hiS)]
      apply WithBot.coe_lt_coe.mpr
      refine lt_of_le_of_ne (maxj i hiS) fun eq ↦ (Finset.mem_erase.mp hi).1 ?_
      exact monomialOrder_injective b ((residue hiS).symm.trans ((congrArg (· %r) eq).trans (residue hj)))
    · have z : U i = 0 := not_ne_iff.mp (fun nn ↦ hiS ((mem i).mpr nn))
      have rp : r ≠ 0 := by omega
      simp [v,z,zero_pow rp,weight_zero]
  intro zero
  have eq : v j = -(∑ i ∈ Finset.univ.erase j, v i) := eq_neg_of_add_eq_zero_left
    ((Finset.add_sum_erase Finset.univ v (Finset.mem_univ j)).trans zero)
  rw [←weight_of_ne W (nz hj),eq,weight_neg] at strict
  exact strict.false

end DimensionGrowth.WeierstrassPole
