/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Saturation of the mixed Hessian directions along a linear singular
component. If three independent mixed rows occur somewhere on an integral
cubic with Hessian rank at most six, every direction orthogonal to all
five singular-space directions, identically in the cubic tensor, must
belong to that five-space. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private theorem hessian_extraDiagonal (M : Mat k n) (sym : M.IsSymm) (U : Submodule k (Vec k n))
    (isotropic : ∀ u∈U,∀ v∈U,v ⬝ᵥ M *ᵥ u=0) (w : Vec k n)
    (orth : ∀ u∈U,w ⬝ᵥ M *ᵥ u=0) (active : w ⬝ᵥ M *ᵥ w≠0) :
    1+2*finrank k (U.map M.mulVecLin)≤M.rank := by
  let V := U ⊔ k ∙ w
  have wV : w∈V := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  have inc : U<V := lt_of_le_of_ne le_sup_left (fun eq ↦ active (orth w (eq ▸ wV)))
  have rad : restrictedMatrixRadical M V=U := by
    apply le_antisymm
    · intro x hx
      obtain ⟨mem,pair⟩ := (mem_restrictedMatrixRadical M V x).mp hx
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp mem
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
      have zero := pair w wV
      change w ⬝ᵥ M *ᵥ (u+t • w)=0 at zero
      rw [mulVec_add,mulVec_smul,dotProduct_add,orth u hu,zero_add,dotProduct_smul,smul_eq_mul] at zero
      simpa [(mul_eq_zero.mp zero).resolve_right active] using hu
    · intro u hu
      apply (mem_restrictedMatrixRadical M V u).mpr
      refine ⟨inc.le hu,?_⟩
      rintro x hx
      obtain ⟨v,hv,p,hp,rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hp
      change (v+t • w) ⬝ᵥ M *ᵥ u=0
      rw [add_dotProduct,smul_dotProduct,isotropic u hu v hv,orth u hu,smul_zero,add_zero]
  have rank := restrictedMatrix_rank_lower M sym V
  dsimp only at rank
  rw [rad] at rank
  have := Submodule.finrank_lt_finrank_of_lt inc
  omega

private theorem hessianColumns_nonzeroMinor (F : Poly k n) (U : Submodule k (Vec k n))
    (x : Vec k n) {r : ℕ} (rank : r≤finrank k (U.map (hessian F x).mulVecLin)) :
    ∃ P : Poly k n,eval x P≠0 ∧ ∀ y,eval y P≠0 → r≤finrank k (U.map (hessian F y).mulVecLin) := by
  let b := finBasis k U
  let B : Matrix (Fin n) (Fin (finrank k U)) k := Matrix.of fun i j ↦ (b j).val i
  have cols : B.col=U.subtype ∘ b := rfl
  have range : B.mulVecLin.range=U := by
    rw [B.range_mulVecLin,cols,Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top,U.range_subtype]
  let T : Mat (Poly k n) n := fun i j ↦ pderiv i (pderiv j F)
  let N := T*B.map C
  have rk (z : Vec k n) : (N.map (eval z)).rank=finrank k (U.map (hessian F z).mulVecLin) := by
    have coeff : (B.map (C : k →+* Poly k n)).map (eval z)=B := by ext i j; exact eval_C ..
    rw [show N=T*B.map C from rfl,Matrix.map_mul,coeff,show T.map (eval z)=hessian F z from rfl,
      ←Matrix.finrank_range_mulVecLin,Matrix.mulVecLin_mul,LinearMap.range_comp,range]
  obtain ⟨i,j,nonzero⟩ := (flagFrame_rank_iff_minor (N.map (eval x)) r).mp ((rk x).symm ▸ rank)
  let P := (N.submatrix i j).det
  have val (z : Vec k n) : eval z P=((N.map (eval z)).submatrix i j).det := (eval z).map_det_submatrix ..
  exact ⟨P,val x ▸ nonzero,fun y hy ↦ rk y ▸ (flagFrame_rank_iff_minor _ r).mpr ⟨i,j,val y ▸ hy⟩⟩

/-- A maximal five-dimensional vector singular subspace of a small-Gauss
sevenfold admits no extra common kernel direction of all its Hessians,
as soon as three mixed Hessian columns are independent on the cubic. -/
theorem sevenfold_singularSpace_hessianKernels [IsAlgClosed k] [CharZero k] {F : Poly k 9}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (rankOn : ∀ x,eval x F=0 → (hessian F x).rank≤6)
    (U : Submodule k (Vec k 9)) (size : finrank k U=5) (inside : (U : Set _)⊆singularCone F)
    (dim : affineDim (singularCone F)≤5)
    (mixed : ∃ y,eval y F=0 ∧ 3≤finrank k (U.map (hessian F y).mulVecLin)) :
    (⨅ u : U,(hessian F u.val).mulVecLin.ker)=U := by
  let V := ⨅ u : U,(hessian F u.val).mulVecLin.ker
  have mem (z : Vec k 9) : z∈V ↔ ∀ u : U,hessian F u.val *ᵥ z=0 := Submodule.mem_iInf _
  have sub : U≤V := by
    intro w hw
    apply (mem w).mpr
    intro u
    have add := cubicGradient_add hom u.val w
    have gz (x : Vec k 9) (hx : x∈U) : gradientAt F x=0 := funext (inside hx).2
    rwa [gz _ (U.add_mem u.property hw),gz _ u.property,gz _ hw,zero_add,add_zero,eq_comm] at add
  obtain ⟨y,hy,cols⟩ := mixed
  obtain ⟨P,py,rankP⟩ := hessianColumns_nonzeroMinor F U y cols
  have singular : (V : Set _)⊆singularCone F := by
    intro w hw
    apply (cubicHessian_self_zero_iff hom w).mp
    by_contra nonzero
    let v := hessian F w *ᵥ w
    let L := linForm v
    have lin : L.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X _ i
    have val (z : Vec k 9) : eval z L=z ⬝ᵥ v := by simp [L,linForm,dotProduct,mul_comm]
    have nl : L≠0 := by
      intro z
      apply nonzero
      funext i
      have pv := val (Pi.single i 1)
      simpa [z] using pv.symm
    let I := Ideal.span {F}
    have prime : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
    have notP : P∉I := fun h ↦ py (by obtain ⟨u,eq⟩ := Ideal.mem_span_singleton.mp h; rw [eq,map_mul,hy,zero_mul])
    have notL : L∉I := by
      intro h
      have deg := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp h) nl
      rw [hom.totalDegree irr.ne_zero,lin.totalDegree nl] at deg
      omega
    have nz : P*L∉vanishingIdeal k (zeroLocus k I) := by
      rw [vanishingIdeal_zeroLocus_eq_radical,prime.radical]
      exact prime.mul_notMem notP notL
    obtain ⟨x,hx,good⟩ : ∃ x∈zeroLocus k I,eval x (P*L)≠0 := by
      by_contra! no
      exact nz no
    rw [map_mul] at good
    have pos : w ⬝ᵥ hessian F x *ᵥ w≠0 := by
      rw [cubicHessian_triple_swap hom,←val]
      exact right_ne_zero_of_mul good
    have pair (u v : Vec k 9) (hu : u∈U) (hv : v∈V) : v ⬝ᵥ hessian F x *ᵥ u=0 := by
      rw [cubicHessian_triple_swap hom,cubicHessian_mul_swap hom v u,
        show hessian F u *ᵥ v=0 from (mem v).mp hv ⟨u,hu⟩,dotProduct_zero]
    have high := hessian_extraDiagonal _ (hessian_isSymm F x) U
      (fun u hu t ht ↦ pair u t hu (sub ht)) w (fun u hu ↦ pair u w hu hw) pos
    have three := rankP x (left_ne_zero_of_mul good)
    have six := rankOn x (hx _ (Ideal.mem_span_singleton_self F))
    omega
  have vd := (affineDim_mono singular).trans dim
  rw [subspace_affineDim] at vd
  apply Eq.symm (Submodule.eq_of_le_of_finrank_le sub ?_)
  rw [size]
  exact_mod_cast vd

end DimensionGrowth
