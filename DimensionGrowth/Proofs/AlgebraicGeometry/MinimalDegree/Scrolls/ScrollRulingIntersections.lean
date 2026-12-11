/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollRulingPlanes
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollRecognitionFromMinors

/-! Distinct members of the scroll ruling meet exactly in the coordinate
space of the degree-zero blocks. All points of the parameter closure lie
on an actual member, including those over infinity. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.ScrollBlocks

variable {k : Type} [Field k] {n r : ℕ} (a : Fin r → ℕ)
  (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k))

/-- The common subspace of the ruling in its given block frame. -/
def zeroBlockSpace : Submodule k (Vec k n) :=
  ⨅ c : Column a,(columnMap a L c).ker

theorem mem_zeroBlockSpace (x : Vec k n) :
    x∈zeroBlockSpace a L ↔ ∀ i, 0<a i → L x i=0 := by
  rw [zeroBlockSpace,Submodule.mem_iInf]
  constructor
  · intro h i pos
    ext j
    cases j using Fin.cases with
    | zero => exact congrArg Prod.fst (show columnMap a L ⟨i,⟨0,pos⟩⟩ x=0 from h _)
    | succ j => exact congrArg Prod.snd (show columnMap a L ⟨i,j⟩ x=0 from h _)
  · intro h ⟨i,j⟩
    apply Prod.ext
    · exact congrFun (h i (Nat.zero_lt_of_lt j.isLt)) j.castSucc
    · exact congrFun (h i (Nat.zero_lt_of_lt j.isLt)) j.succ

theorem zeroBlockSpace_finrank :
    finrank k (zeroBlockSpace a L)=Fintype.card {i : Fin r // a i=0} := by
  classical
  let U := zeroBlockSpace a L
  let f : U →ₗ[k] ({i : Fin r // a i=0} → k) := LinearMap.pi (fun i ↦
    (((LinearMap.proj 0).comp (LinearMap.proj i.val)).comp L.toLinearMap).comp U.subtype)
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext; apply L.injective; ext i j
    by_cases e : a i=0
    · have j0 : j=0 := Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)
      subst j; exact congrFun eq ⟨i,e⟩
    · have hx := (mem_zeroBlockSpace a L x.val).mp x.property i (Nat.pos_of_ne_zero e)
      have hy := (mem_zeroBlockSpace a L y.val).mp y.property i (Nat.pos_of_ne_zero e)
      exact congrFun (hx.trans hy.symm) j
  have onto : Function.Surjective f := by
    intro u
    let y (i : Fin r) (_ : Fin (a i+1)) := if e : a i=0 then u ⟨i,e⟩ else 0
    have mem : L.symm y ∈ U := (mem_zeroBlockSpace a L _).mpr fun i pos ↦ by
      rw [L.apply_symm_apply]; ext j; simp [y,Nat.ne_of_gt pos]
    refine ⟨⟨L.symm y,mem⟩,?_⟩
    ext i
    change L (L.symm y) i.val 0=u i
    simp [y,i.property]
  exact (LinearEquiv.ofBijective f ⟨inj,onto⟩).finrank_eq.trans (finrank_fintype_fun_eq_card ..)

/-- The boundary point of the base has the same intersections as the affine
members. This includes the scroll cones with a positive-dimensional vertex. -/
theorem rulingPlane_inf {p q : Option k} (ne : p≠q) :
    rulingPlane a L p ⊓ rulingPlane a L q=zeroBlockSpace a L := by
  ext x
  change (x∈rulingPlane a L p ∧ x∈rulingPlane a L q) ↔ x∈zeroBlockSpace a L
  rw [mem_rulingPlane,mem_rulingPlane,zeroBlockSpace,Submodule.mem_iInf]
  constructor
  · rintro ⟨hp,hq⟩ c
    let z := columnMap a L c x
    have e : directionForm p z=0 := hp c
    have f : directionForm q z=0 := hq c
    change z=0
    cases p with
    | none =>
      cases q with
      | none => exact (ne rfl).elim
      | some b =>
        change z.1=0 at e
        change z.2-b*z.1=0 at f
        exact Prod.ext e (by simpa [e] using f)
    | some b =>
      change z.2-b*z.1=0 at e
      cases q with
      | none =>
        change z.1=0 at f
        exact Prod.ext f (by simpa [f] using e)
      | some t =>
        change z.2-t*z.1=0 at f
        have diff : b-t≠0 := sub_ne_zero.mpr (fun h ↦ ne (congrArg some h))
        have zero := (mul_eq_zero.mp (show (b-t)*z.1=0 by linear_combination f-e)).resolve_left diff
        exact Prod.ext zero (by simpa [zero] using e)
  · intro h
    have zero (c : Column a) : columnMap a L c x=0 := h c
    exact ⟨fun c ↦ by rw [zero,map_zero],fun c ↦ by rw [zero,map_zero]⟩

/-- Actual ruling planes cover the scroll defined as a Zariski closure. -/
theorem mem_parameterClosure_iff_ruling (x : Vec k n) :
    x∈zeroLocus k (vanishingIdeal k (scrollParameters a L)) ↔ ∃ p, x∈rulingPlane a L p := by
  constructor
  · intro h
    obtain ⟨s,t,u,values⟩ := parameters_of_minors a L x (fun i j ↦ h _ (minorIdeal_le a L (minor_mem a L i j)))
    by_cases e : s=0
    · refine ⟨none,(mem_rulingPlane a L none x).mpr fun ⟨i,j⟩ ↦ ?_⟩
      change L x i j.castSucc=0
      simp [values,e,zero_pow (Nat.sub_ne_zero_of_lt j.isLt)]
    · refine ⟨some (t/s),(mem_rulingPlane a L _ x).mpr fun ⟨i,j⟩ ↦ ?_⟩
      change L x i j.succ-(t/s)*L x i j.castSucc=0
      rw [values,values,Fin.val_succ,Fin.val_castSucc]
      have shift : a i-j.val=a i-(j.val+1)+1 := by have := j.isLt;omega
      rw [shift,pow_succ s,pow_succ t]
      field_simp [e]; ring
  · rintro ⟨p,h⟩
    exact zeroLocus_vanishingIdeal_le _ (rulingPlane_subset_parameters a L p h)

end DimensionGrowth.ScrollBlocks
