/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollRulingPlanes

/-! A linear subspace transverse to the scroll ruling is supported on
the vertex blocks and the degree-one blocks. Modulo the vertex it is a
single projective line, meeting every ruling in one point. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.ScrollBlocks

variable {k : Type} [Field k] {n r : ℕ} (a : Fin r → ℕ)
  (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k))
  (W : Submodule k (Vec k n))

/-- Coordinates of a linear space in the second ruling of the rank-one matrix
locus. Its nonzero matrix columns come from blocks of degree one. -/
structure Directrix where
  pivot : Column a
  onto : Function.Surjective ((columnMap a L pivot).comp W.subtype)
  weight : Column a → k
  values : ∀ (c : Column a) (x : W),
    columnMap a L c x.val = weight c • columnMap a L pivot x.val

namespace Directrix

variable {a L W} (D : Directrix a L W)
include D

theorem weight_pivot : D.weight D.pivot=1 := by
  obtain ⟨x,hx⟩ := D.onto (1,0)
  change columnMap a L D.pivot x.val=(1,0) at hx
  simpa [hx] using (congrArg Prod.fst (D.values D.pivot x)).symm

theorem weight_long (c : Column a) (long : 2≤a c.1) : D.weight c=0 := by
  have adjacent (i : Fin r) (j : ℕ) (h : j+1<a i) :
      D.weight ⟨i,⟨j,by omega⟩⟩=0 ∧ D.weight ⟨i,⟨j+1,h⟩⟩=0 := by
    let s : Column a := ⟨i,⟨j,by omega⟩⟩
    let t : Column a := ⟨i,⟨j+1,h⟩⟩
    have same (x : W) : (columnMap a L s x.val).2=(columnMap a L t x.val).1 := rfl
    obtain ⟨u,hu⟩ := D.onto (0,1)
    obtain ⟨v,hv⟩ := D.onto (1,0)
    change columnMap a L D.pivot u.val=(0,1) at hu
    change columnMap a L D.pivot v.val=(1,0) at hv
    exact ⟨by simpa only [D.values s,D.values t,hu,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,
          mul_one,mul_zero] using same u,
      by simpa only [D.values s,D.values t,hv,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,
          mul_one,mul_zero] using (same v).symm⟩
  obtain ⟨i,⟨j,hj⟩⟩ := c
  cases j with
  | zero => exact (adjacent i 0 (by exact long)).1
  | succ j => exact (adjacent i j hj).2

theorem pivot_degree : a D.pivot.1=1 := by
  have pos := D.pivot.2.isLt
  by_contra e
  have bad := D.weight_long D.pivot (by omega)
  exact one_ne_zero (D.weight_pivot.symm.trans bad)

theorem block_zero (i : Fin r) (long : 2≤a i) (x : W) : L x.val i=0 := by
  have zero (j : Fin (a i)) : columnMap a L ⟨i,j⟩ x.val=0 := by
    rw [D.values,D.weight_long ⟨i,j⟩ long,zero_smul]
  ext j
  cases j using Fin.cases with
  | zero =>
    exact congrArg Prod.fst (zero ⟨0,by omega⟩)
  | succ j => exact congrArg Prod.snd (zero j)

/-- The codimension inside a transverse space of its intersection with
each individual ruling plane is exactly one. -/
theorem ruling_intersection (p : Option k) :
    finrank k ↥(W ⊓ rulingPlane a L p)+1=finrank k W := by
  let f := (directionForm p).comp ((columnMap a L D.pivot).comp W.subtype)
  have onto : Function.Surjective f := (directionForm_surjective p).comp D.onto
  have ker : f.ker.map W.subtype=W ⊓ rulingPlane a L p := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨y.property,(mem_rulingPlane a L p _).mpr fun c ↦ ?_⟩
      change directionForm p (columnMap a L D.pivot y.val)=0 at hy
      change directionForm p (columnMap a L c y.val)=0
      rw [D.values,map_smul,hy,smul_zero]
    · rintro ⟨hw,hp⟩
      exact ⟨⟨x,hw⟩,(mem_rulingPlane a L p x).mp hp D.pivot,rfl⟩
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self,←Submodule.finrank_map_subtype_eq W,ker] at h
  omega

private theorem kernel_block {x : W} (hx : columnMap a L D.pivot x.val=0) (i : Fin r) (pos : 0<a i) :
    L x.val i=0 := by
  have zero (j : Fin (a i)) : columnMap a L ⟨i,j⟩ x.val=0 := by rw [D.values,hx,smul_zero]
  ext j
  cases j using Fin.cases with
  | zero => exact congrArg Prod.fst (zero ⟨0,pos⟩)
  | succ j => exact congrArg Prod.snd (zero j)

/-- Only the degree-zero block coordinates can lie in the kernel of the
two varying coordinates on the directrix. -/
theorem finrank_le : finrank k W ≤ Fintype.card {i : Fin r // a i=0}+2 := by
  classical
  let f := (columnMap a L D.pivot).comp W.subtype
  let h : f.ker →ₗ[k] ({i : Fin r // a i=0} → k) :=
    LinearMap.pi (fun i ↦ (((LinearMap.proj 0).comp (LinearMap.proj i.val)).comp L.toLinearMap).comp
      (W.subtype.comp f.ker.subtype))
  have inj : Function.Injective h := by
    intro x y eq
    apply Subtype.ext; apply Subtype.ext; apply L.injective
    ext i j
    by_cases e : a i=0
    · have j0 : j=0 := Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)
      subst j
      exact congrFun eq ⟨i,e⟩
    · exact (congrFun (D.kernel_block x.property i (Nat.pos_of_ne_zero e)) j).trans
        (congrFun (D.kernel_block y.property i (Nat.pos_of_ne_zero e)) j).symm
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  have dim := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr D.onto,finrank_top,Module.finrank_prod,finrank_self] at dim
  simpa only [finrank_fintype_fun_eq_card] using
    (show finrank k W≤finrank k ({i : Fin r // a i=0} → k)+2 by omega)

end Directrix

/-- Every linear space in the actual parameter closure is contained in
one ruling plane or has the simultaneous degree-one-block description. -/
theorem linearSpace_classification
    (sub : (W : Set (Vec k n))⊆zeroLocus k (vanishingIdeal k (scrollParameters a L))) :
    (∃ p, W≤rulingPlane a L p) ∨ Nonempty (Directrix a L W) := by
  classical
  let B (c : Column a) := (columnMap a L c).comp W.subtype
  have rel (x : W) (i j : Column a) : (B i x).1*(B j x).2=(B i x).2*(B j x).1 := by
    have eq : eval x.val (minor a L i j)=0 := sub x.property _ (minorIdeal_le a L (minor_mem a L i j))
    change L x.val i.1 i.2.castSucc*L x.val j.1 j.2.succ=L x.val i.1 i.2.succ*L x.val j.1 j.2.castSucc
    simpa only [minor,map_sub,map_mul,upper,lower,eval_entry,sub_eq_zero,mul_comm (L x.val j.1 j.2.castSucc)]
      using eq
  rcases columnFamily_direction_or_surjective B rel with ⟨p,h⟩ | ⟨c,onto⟩
  · exact Or.inl ⟨p,fun x hx ↦ (mem_rulingPlane a L p x).mpr (fun j ↦ h j ⟨x,hx⟩)⟩
  · choose w hw using fun j ↦ column_eq_scalar_of_surjective (B c) (B j) onto (fun x ↦ rel x c j)
    exact Or.inr ⟨⟨c,onto,w,hw⟩⟩

end DimensionGrowth.ScrollBlocks
