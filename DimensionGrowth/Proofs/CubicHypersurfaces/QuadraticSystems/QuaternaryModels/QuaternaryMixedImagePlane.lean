/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryBaseLineMixedRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalPlaneImage
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FullImageFiniteFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreOutputDescent
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! At a fixed binary direction the mixed columns parameterize an
affine plane. If its span has dimension three, a quaternary system
of image dimension three cannot have any other output direction. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.QuaternaryBaseFrame
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {f : ℕ} {M : NormalForms k 4 f}

omit [CharZero k] in
private theorem mixedSlice_vanishingIdeal (D : QuaternaryBaseFrame M) (x : Vec k 2) :
    vanishingIdeal k (Set.range M.mapValue) ≤
      vanishingIdeal k (((D.columns x).range ⊔ k ∙ M.mapValue (D.source (x,0)) : Submodule k (Vec k f)) : Set (Vec k f)) := by
  let c := M.mapValue (D.source (x,0))
  intro P rel z hz
  obtain ⟨v,⟨y,rfl⟩,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hb
  let u := D.columns x y
  have nonzero (s : k) (ns : s≠0) : eval (u+s • c) P=0 := by
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq s (by decide : 0<2)
    have realized : M.mapValue (t • D.source (x,s⁻¹ • y))=u+s • c := by
      rw [M.quadraticValue_scale,ht,D.split_columns,smul_add,map_smul,smul_inv_smul₀ ns,add_comm]
    exact rel _ ⟨_,realized⟩
  obtain ⟨g,evalg,_⟩ := affineLine_polar_evaluation P u c
  have prod : Polynomial.X*g=0 := Polynomial.funext fun s ↦ by
    rw [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_zero]
    by_cases ns : s=0
    · simp [ns]
    · rw [evalg,nonzero s ns,mul_zero]
  have zero := (mul_eq_zero.mp prod).resolve_left Polynomial.X_ne_zero
  exact (evalg a).symm.trans (by rw [zero,Polynomial.eval_zero])

/-- For a non-generically finite system with four or more independent
outputs, every full-rank mixed slice contains the zero output. -/
theorem centre_mem_columns_of_not_genericallyFinite (D : QuaternaryBaseFrame M) (many : 4≤f)
    (failure : ¬M.genericallyFinite) (x : Vec k 2) (rank : finrank k (D.columns x).range=2) :
    M.mapValue (D.source (x,0))∈(D.columns x).range := by
  classical
  let V := (D.columns x).range
  let c := M.mapValue (D.source (x,0))
  let W := V⊔k ∙ c
  by_contra out
  have dw : finrank k W=3 := (Submodule.finrank_sup_span_singleton out).trans (by rw [rank])
  let I := vanishingIdeal k (Set.range M.mapValue)
  let J := vanishingIdeal k (W : Set (Vec k f))
  have sub : I≤J := D.mixedSlice_vanishingIdeal x
  obtain ⟨P,np,lower⟩ := fourQuadrics_genericJacobian M.outputs M.quadratic M.independent many
  obtain ⟨y,ny⟩ : ∃ y,eval y P≠0 := by
    by_contra! vanish
    exact np (MvPolynomial.funext fun y ↦ (vanish y).trans (map_zero _).symm)
  have cap (v) : (jacobian M.outputs v).rank≤3 := by
    by_contra! large
    exact failure (normalForms_genericallyFinite_of_rank M ⟨v,by omega⟩)
  have image : ringKrullDim (Poly k f ⧸ I)=3 := polynomialImage_dimension_of_jacobian M.outputs cap ⟨y,lower y ny⟩
  have wd : ringKrullDim (Poly k f ⧸ J)=3 := by
    exact (subspace_affineDim W).trans (by rw [dw];rfl)
  have same : I=J := by
    by_contra ne
    obtain ⟨g,gj,gi⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne sub ne)
    let prime : I.IsPrime := by
      change (vanishingIdeal k (Set.range (fun x i ↦ eval x (M.outputs i)))).IsPrime
      rw [polynomialOutput_relationIdeal]
      exact RingHom.ker_isPrime _
    have ng : Ideal.Quotient.mk I g≠0 := fun z ↦ gi (Ideal.Quotient.eq_zero_iff_mem.mp z)
    have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor sub) (Ideal.Quotient.factor_surjective sub)
      (mem_nonZeroDivisors_of_ne_zero ng)
      (show Ideal.Quotient.factor sub (Ideal.Quotient.mk I g)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr gj)
    rw [image,wd] at drop
    norm_num at drop
  have inc : Set.range M.mapValue⊆W := by
    rw [←subspace_zeroLocus W]
    change Set.range M.mapValue⊆zeroLocus k J
    rw [←same]
    exact zeroLocus_vanishingIdeal_le _
  have all := Submodule.span_le.mpr inc
  rw [normalQuadrics_spanValues] at all
  have bound := Submodule.finrank_mono all
  rw [finrank_top,finrank_fin_fun,dw] at bound
  omega

end DimensionGrowth.QuaternaryBaseFrame
