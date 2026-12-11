/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Cubics
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! Rank drop in a symmetric pencil regular on the quotient by its common radical (the regular
quotient count in eight effective variables). The parameter of the drop is geometric. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] {m : ℕ}

/-- The kernel common to all members of the homogeneous pencil. -/
@[expose] def commonRadical (P : Pencil k m) : Submodule k (Vec k m) :=
  ⨅ u : Vec k 2, (P.matrix u).mulVecLin.ker

private theorem symm_range (A : Mat k m) (sym : A.IsSymm) :
    A.mulVecLin.range = coordinateAnnihilator A.mulVecLin.ker := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,rfl⟩
    refine (mem_coordinateAnnihilator _ _).mpr fun y hy ↦ ?_
    change A *ᵥ x ⬝ᵥ y=0
    rw [dotProduct_comm,sym.dotProduct_mulVec_comm,show A *ᵥ y=0 from hy,dotProduct_zero]
  · have h := A.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at h
    exact le_of_eq (Nat.add_left_cancel ((coordinateAnnihilator_rank A.mulVecLin.ker).trans
      ((Nat.add_comm ..).trans h).symm))

private theorem transverse_parameter (t : Vec k 2) : ∃ u : Vec k 2, ∀ a : k, u-a • t≠0 := by
  by_cases z : t 0=0
  · refine ⟨![1,0],fun a eq ↦ ?_⟩
    simpa [z] using congrFun eq 0
  · refine ⟨![0,1],fun a eq ↦ ?_⟩
    have zero : a=0 := (mul_eq_zero.mp (by simpa using congrFun eq 0 : a*t 0=0)).resolve_right z
    simpa [zero] using congrFun eq 1

/-- At a member attaining exactly the common kernel, the rank is
strictly greater than the geometric minimum rank if the latter is
positive. This also covers a pencil whose common radical is nonzero. -/
theorem regularModRadical_rankDrop [IsAlgClosed k] (P : Pencil k m) {r : ℕ} (pos : 0<r)
    (minRank : P.minRank r) (regular : P.regularModRadical) :
    ∃ t : Vec k 2, t≠0 ∧ (P.matrix t).mulVecLin.ker=P.commonRadical ∧
      r<(P.matrix t).rank ∧ (P.matrix t).rank+finrank k P.commonRadical=m := by
  obtain ⟨t,ht,kernel⟩ := regular
  let A := P.matrix t
  have eq : A.mulVecLin.ker=P.commonRadical := by
    ext x
    change A *ᵥ x=0 ↔ x∈⨅ u : Vec k 2, (P.matrix u).mulVecLin.ker
    rw [Submodule.mem_iInf]
    exact kernel x
  have rankNull := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at rankNull
  refine ⟨t,ht,eq,?_,eq ▸ rankNull⟩
  obtain ⟨u,apart⟩ := transverse_parameter t
  let B := P.matrix u
  have both : A.mulVecLin.ker ≤ B.mulVecLin.ker := fun x hx ↦ (kernel x).mp hx u
  have sym (v : Vec k 2) : (P.matrix v).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  have image : B.mulVecLin.range ≤ A.mulVecLin.range := by
    rw [symm_range B (sym u),symm_range A (sym t)]
    exact fun x hx ↦ (mem_coordinateAnnihilator _ _).mpr fun y hy ↦
      (mem_coordinateAnnihilator _ _).mp hx y (both hy)
  let W := A.mulVecLin.range
  have dimW : 0<finrank k W := (pos.trans_le (minRank t ht)).trans_eq (finrank_range_mulVecLin A).symm
  let : Nontrivial W := finrank_pos_iff.mp dimW
  obtain ⟨J,right⟩ := A.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr A.mulVecLin.surjective_rangeRestrict)
  let T : Module.End k W := (B.mulVecLin.codRestrict W (fun x ↦ image ⟨x,rfl⟩)).comp J
  obtain ⟨μ,ev⟩ := T.exists_eigenvalue
  obtain ⟨v,hv⟩ := ev.exists_hasEigenvector
  let p := u-μ • t
  have ax : A *ᵥ J v = v.val := congrArg Subtype.val (DFunLike.congr_fun right v)
  have bx : B *ᵥ J v = μ • v.val := congrArg Subtype.val hv.apply_eq_smul
  have matrix : P.matrix p=B-μ • A := by
    ext i j
    simp [p,A,B,Pencil.matrix]
    ring
  have larger : A.mulVecLin.ker < (P.matrix p).mulVecLin.ker := by
    refine lt_of_le_of_ne (fun x hx ↦ (kernel x).mp hx p) (fun equal ↦ ?_)
    have hit : J v∈(P.matrix p).mulVecLin.ker := by
      change (P.matrix p) *ᵥ J v=0
      rw [matrix,Matrix.sub_mulVec,Matrix.smul_mulVec,bx,ax,sub_self]
    have z : J v∈A.mulVecLin.ker := equal.symm ▸ hit
    exact hv.2 (Subtype.ext (ax.symm.trans z))
  have strict := Submodule.finrank_lt_finrank_of_lt larger
  have nr := (P.matrix p).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at nr
  have lower := minRank p (apart μ)
  change r<A.rank
  omega

/-- A six-variable pencil of minimum rank three that is regular
modulo its common radical is regular, or has precisely one or two
common radical directions and generic rank five or four. -/
theorem six_regularRadical_alternatives [IsAlgClosed k] (P : Pencil k 6)
    (minimum : P.minRank 3) (regular : P.regularModRadical) :
    P.regular ∨ ∃ t : Vec k 2, t≠0 ∧ (P.matrix t).mulVecLin.ker=P.commonRadical ∧
      ((finrank k P.commonRadical=1 ∧ (P.matrix t).rank=5) ∨
       (finrank k P.commonRadical=2 ∧ (P.matrix t).rank=4)) := by
  obtain ⟨t,ht,kernel,rank,dim⟩ := regularModRadical_rankDrop P (by decide) minimum regular
  by_cases empty : finrank k P.commonRadical=0
  · left
    refine ⟨t,?_⟩
    have inj := LinearMap.ker_eq_bot.mp (kernel.trans (Submodule.finrank_eq_zero.mp empty))
    exact Matrix.mulVec_injective_iff_isUnit.mp inj |>.map Matrix.detMonoidHom |>.ne_zero
  · right
    exact ⟨t,ht,kernel,by omega⟩

end DimensionGrowth.Pencil
