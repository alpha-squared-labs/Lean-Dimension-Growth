/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagTensor
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SymmetricPrincipalMinor
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilRadicalRanks
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! Constant-rank symmetric pencils on the geometric projective line. -/
public noncomputable section
open Matrix Module Polynomial
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] {n r : ℕ}

/-- Two principal minors of maximal size have square product, with the
mixed minor giving the square root. -/
theorem maximalMinor_product (M : Mat k n) (sym : M.IsSymm) (rk : M.rank = r)
    (I J : Fin r → Fin n) :
    (M.submatrix I I).det * (M.submatrix J J).det = (M.submatrix I J).det ^ 2 := by
  let V := M.mulVecLin.ker
  have dim := V.finrank_quotient_add_finrank
  have size := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rk] at size
  let e := (finBasisOfFinrankEq k (Vec k n ⧸ V) (Nat.add_right_cancel (dim.trans size.symm))).equivFun
  let L := e.toLinearMap.comp V.mkQ
  have onto : Function.Surjective L := e.surjective.comp V.mkQ_surjective
  have ker : L.ker ≤ V := by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero V).mp (e.map_eq_zero_iff.mp hx)
  obtain ⟨s,sectionEq⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have factor := symmetricMatrix_quotient M sym L s sectionEq ker
  conv_lhs => rw [factor]
  conv_rhs => rw [factor]
  simp only [symmetricFactor_minor]
  ring

private def affineMinor (P : Pencil k n) (I J : Fin r → Fin n) : k[X] :=
  (Matrix.of fun u v ↦ X * Polynomial.C (P.M₀ (I u) (J v)) + Polynomial.C (P.M₁ (I u) (J v))).det

private theorem affineMinor_eval (P : Pencil k n) (I J : Fin r → Fin n) (x : k) :
    (affineMinor P I J).eval x = ((P.matrix ![x,1]).submatrix I J).det := by
  rw [affineMinor,←coe_evalRingHom,(evalRingHom x).map_det]
  congr 1
  ext i j
  simp [matrix]
  exact mul_comm ..

/-- A symmetric pencil of constant rank on all geometric directions has
even rank. At each finite point compare its fixed principal minor with a
principal minor invertible there. The mixed-minor identity gives even
root multiplicity. The minor chosen at infinity has full degree. -/
theorem constantRank_even [IsAlgClosed k] [Infinite k] (P : Pencil k n)
    (constant : ∀ t : Vec k 2, t ≠ 0 → (P.matrix t).rank = r) : Even r := by
  classical
  have atInfinity : P.M₀.rank = r := by
    simpa [matrix] using constant ![1,0] (fun h ↦ one_ne_zero (congrFun h 0))
  obtain ⟨I,inv⟩ := symmetric_principalMinor P.M₀ P.sym₀ r atInfinity
  let A := P.M₀.submatrix I I
  let B := P.M₁.submatrix I I
  let D := Polynomial.C A.det * (-(A⁻¹ * B)).charpoly
  have unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp inv
  have degree : D.natDegree = r := by
    rw [show D = _ from rfl, natDegree_C_mul unit.ne_zero,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  have nz : D ≠ 0 := mul_ne_zero (C_ne_zero.mpr unit.ne_zero) (Matrix.charpoly_monic _).ne_zero
  have original : D = affineMinor P I I := by
    apply Polynomial.funext
    intro x
    rw [affineMinor_eval]
    change (Polynomial.C A.det * (-(A⁻¹ * B)).charpoly).eval x = _
    rw [eval_mul,eval_C,Matrix.eval_charpoly,sub_neg_eq_add,←Matrix.det_mul,mul_add,
      ←Matrix.mul_assoc,A.mul_nonsing_inv unit,one_mul]
    congr 1
    simp [A,B,matrix,←Matrix.smul_eq_mul_diagonal]
    rfl
  have finiteRank (x : k) := constant ![x,1] (fun h ↦ one_ne_zero (congrFun h 1))
  have symmetric (t : Vec k 2) : (P.matrix t).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  have evenOrder (x : k) : 2 ∣ D.rootMultiplicity x := by
    obtain ⟨J,good⟩ := symmetric_principalMinor _ (symmetric ![x,1]) r (finiteRank x)
    let E := affineMinor P J J
    let H := affineMinor P I J
    have goodAt : E.eval x ≠ 0 := (affineMinor_eval P J J x).trans_ne
      ((Matrix.isUnit_iff_isUnit_det _).mp good).ne_zero
    have en : E ≠ 0 := fun h ↦ goodAt (h ▸ eval_zero)
    have rel : D * E = H * H := by
      apply Polynomial.funext
      intro y
      simp only [original,E,H,eval_mul,affineMinor_eval]
      exact (maximalMinor_product _ (symmetric ![y,1]) (finiteRank y) I J).trans (pow_two _)
    have hn : H * H ≠ 0 := rel ▸ mul_ne_zero nz en
    have order := congrArg (rootMultiplicity x) rel
    rw [rootMultiplicity_mul (mul_ne_zero nz en),rootMultiplicity_mul hn,
      rootMultiplicity_eq_zero goodAt,add_zero] at order
    exact ⟨H.rootMultiplicity x,by omega⟩
  apply even_iff_two_dvd.mpr
  rw [←degree,(IsAlgClosed.splits D).natDegree_eq_card_roots,
    ←Multiset.sum_count_eq_card (s := D.roots.toFinset) (m := D.roots) (by simp)]
  exact Finset.dvd_sum fun x _ ↦ (D.count_roots (a := x)) ▸ evenOrder x

end DimensionGrowth.Pencil
