/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldPencilReflection
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TransverseQuadricIrreducibility
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Nullstellensatz

/-! A second quadratic homogeneous form constant on a level of an
irreducible quadric is proportional to it. Thus a pencil with every
geometric member of rank at least three has no rank-six member under
the sevenfold small-Gauss bound. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {m n : ℕ}

omit [CharZero k] in
/-- At a nonzero level, scale back on the principal open. At the null
level use the prime ideal of the homogeneous quadric. -/
theorem quadric_constantLevel_proportional {A B : Poly k m} (ha : A.IsHomogeneous 2) (hb : B.IsHomogeneous 2)
    (irr : Irreducible A) {c d : k} (constant : ∀ x,eval x A=c → eval x B=d) :
    ∃ a : k,∀ x,eval x B=a*eval x A := by
  by_cases zero : c=0
  · have origin {Q : Poly k m} (h : Q.IsHomogeneous 2) : eval 0 Q=0 := by
      rw [eval_zero]; exact h.coeff_eq_zero (d:=0) (by simp)
    have zd : d=0 := (constant 0 ((origin ha).trans zero.symm)).symm.trans (origin hb)
    let I := Ideal.span {A}
    have prime : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
    have mem : B∈vanishingIdeal k (zeroLocus k I) := fun x hx ↦ (constant x ((hx A (Ideal.mem_span_singleton_self A)).trans zero.symm)).trans zd
    rw [IsPrime.vanishingIdeal_zeroLocus I] at mem
    obtain ⟨g,eq⟩ := Ideal.mem_span_singleton.mp mem
    by_cases ng : g=0
    · exact ⟨0,fun x ↦ by simp [eq,ng]⟩
    have deg := hb.totalDegree_le
    rw [eq,totalDegree_mul_of_isDomain irr.ne_zero ng,ha.totalDegree irr.ne_zero] at deg
    obtain scalar := totalDegree_eq_zero_iff_eq_C.mp (show g.totalDegree=0 by omega)
    exact ⟨_,fun x ↦ by rw [eq,map_mul,scalar,eval_C,mul_comm]⟩
  · let G := MvPolynomial.C c*B-MvPolynomial.C d*A
    have id : A*G=0 := MvPolynomial.funext fun x ↦ by
      rw [map_zero,map_mul]
      by_cases nz : eval x A=0
      · simp [nz]
      obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (c/(eval x A)) (by decide : 0<2)
      have sa : eval (s • x) A=c := by rw [ha.eval_smul,hs,div_mul_cancel₀ _ nz]
      have sb := constant _ sa
      rw [hb.eval_smul,hs,div_mul_eq_mul_div,div_eq_iff nz] at sb
      simp [G,sb]
    have eq := (mul_eq_zero.mp id).resolve_left irr.ne_zero
    refine ⟨d/c,fun x ↦ ?_⟩
    have val := congrArg (eval x) eq
    change eval x (MvPolynomial.C c*B-MvPolynomial.C d*A)=eval x 0 at val
    rw [map_sub,map_mul,map_mul,eval_C,eval_C,map_zero,sub_eq_zero] at val
    field_simp
    linear_combination val

/-- If every nonzero member has rank at least three, no affine level
of a rank-at-least-three member determines all the other quadratic
values. This includes the null cone of any regular member. -/
theorem level_nonconstant (P : Pencil k m) (minimum : P.minRank 3) (t : Vec k 2)
    (large : 3≤(P.matrix t).rank) (c : k) :
    ¬∀ s : Vec k 2, ∃ d : k, ∀ x,quad (P.matrix t) x=c → quad (P.matrix s) x=d := by
  intro levels
  obtain ⟨s,apart⟩ : ∃ s : Vec k 2,∀ a : k,s-a • t≠0 := by
    by_cases z : t 0=0
    · exact ⟨![1,0],fun a h ↦ by simpa [z] using congrFun h 0⟩
    refine ⟨![0,1],fun a h ↦ ?_⟩
    have az := (mul_eq_zero.mp (by simpa using congrFun h 0 : a*t 0=0)).resolve_right z
    simpa [az] using congrFun h 1
  let Q (u : Vec k 2) := flagFrameQuadric (P.matrix u)
  have evalQ (u : Vec k 2) (x : Vec k m) : eval x (Q u)=quad (P.matrix u) x := flagFrameQuadric_eval ..
  have sym (v : Vec k 2) : (P.matrix v).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  have rank (u : Vec k 2) : effective (Q u)=(P.matrix u).rank := flagFrameQuadric_effective _ (sym u)
  obtain ⟨d,level⟩ := levels s
  obtain ⟨a,multiple⟩ := quadric_constantLevel_proportional (flagFrameQuadric_homogeneous _)
    (flagFrameQuadric_homogeneous _) (quadric_irreducible_of_effective (P:=Q t) (flagFrameQuadric_homogeneous _)
      (large.trans_eq (rank t).symm)) (c:=c) (d:=d) (fun x hx ↦
        (evalQ s x).trans (level x ((evalQ t x).symm.trans hx)))
  let v := s-a • t
  have mat : P.matrix v=P.matrix s-a • P.matrix t := by
    simpa [v,sub_eq_add_neg] using P.matrix_combination s t (1:k) (-a)
  have vanish : Q v=0 := MvPolynomial.funext (fun x ↦ by
    have id := multiple x
    change eval x (Q s)=a*eval x (Q t) at id
    rw [evalQ,evalQ] at id
    rw [evalQ,mat,map_zero]
    change x ⬝ᵥ (P.matrix s-a • P.matrix t) *ᵥ x=0
    rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    exact sub_eq_zero.mpr id)
  have high : 3≤effective (Q v) := (minimum v (apart a)).trans_eq (rank v).symm
  have eq := quadricHessian_rank_effective (show (Q v).IsHomogeneous 2 from flagFrameQuadric_homogeneous _)
  rw [←eq,vanish,map_zero,Matrix.rank_zero] at high
  omega

/-- A second member is nonzero at a point of the null cone of a
regular member. The point gives a nonsingular Hessian minor of the
cubic after reintroducing the normal directions. -/
theorem regular_isotropicWitness (P : Pencil k 6) (minimum : P.minRank 3) (regular : P.regular) :
    ∃ (p u : Vec k 2) (x : Vec k 6), (P.matrix p).det≠0 ∧
      quad (P.matrix p) x=0 ∧ quad (P.matrix u) x≠0 := by
  obtain ⟨p,nz⟩ := regular
  have large : 3≤(P.matrix p).rank := by rw [rank_of_det_ne_zero nz]; decide
  refine ⟨p,?_⟩
  by_contra! all
  exact P.level_nonconstant minimum p large 0 (fun u ↦ ⟨0,fun x hx ↦ all u x nz hx⟩)

/-- The normal pencil of a small-Gauss sevenfold cannot contain a rank-six
member when all nonzero members have rank at least three. -/
theorem smallGauss_noRankSix (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ z,eval z F=0 → (hessian F z).rank≤6) (model : P.hasModel F) (minimum : P.minRank 3)
    (t : Vec k 2) : (P.matrix t).rank≠6 := by
  intro six
  obtain ⟨c,levels⟩ := P.sixMember_simultaneousLevel hom on model t six
  exact P.level_nonconstant minimum t (by omega) c levels

end DimensionGrowth.Pencil
