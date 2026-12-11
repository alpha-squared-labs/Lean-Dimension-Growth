/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryHessian
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineRestrictedPencil
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import Mathlib.Algebra.MvPolynomial.Funext

/-! Rank five in the quadric-span count in effective rank nine when the nonzero radical polar is a
multiple of the square of the normal equation. This is the exceptional
case of the rank-five argument on a constant-y plane. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [NeZero (2:k)] {n R : ℕ} {F : Poly k n}

private theorem offCentre_restrictedRadical (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)}
    (flag : normalFlag F A S H R) {p : Vec k n} (off : p∉H) : restrictedMatrixRadical (hessian F p) S=A := by
  obtain ⟨_,_,_,y,Q,_,sym,hyper,grad,rad,_⟩ := flag
  have py : p ⬝ᵥ y≠0 := fun h ↦ off ((Set.ext_iff.mp hyper p).mpr ((dotProduct_comm ..).trans h))
  ext x
  rw [mem_restrictedMatrixRadical,←SetLike.mem_coe (p:=A),rad]
  refine and_congr_right fun hx ↦ forall_congr' fun v ↦ forall_congr' fun hv ↦ ?_
  change v ⬝ᵥ hessian F p *ᵥ x=0 ↔ v ⬝ᵥ Q *ᵥ x=0
  rw [cubicHessian_triple_swap hom,normalGradient_hessianPair hom sym grad hv hx,dotProduct_smul,smul_eq_mul]
  simp [mul_eq_zero,py,NeZero.ne (2:k)]

/-- The original square radical polar supplies the nonzero cross
entry with the transverse normal. On H the tangent binary block and
the transverse rank-R block already give rank at least R+2. -/
theorem oneBinaryOutput_squareRadical_hessianRank [Infinite k] (hom : F.IsHomogeneous 3)
    {A E S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) (binary : oneBinaryOutput F E S H)
    (a : Vec k n) (ha : a∈A) (l : Vec k n →ₗ[k] k) (hyper : H=l.ker) (c : k) (nc : c≠0)
    (square : ∀ x : Vec k n, eval x (polar F a)=c*(l x)^2) : ∃ h, R+4≤(hessian F h).rank := by
  have hd := flag.2.2.1
  have proper : H≠⊤ := by rintro rfl; rw [finrank_top,finrank_fin_fun] at hd; omega
  obtain ⟨p,_,off⟩ := Set.not_subset.mp (show ¬(⊤ : Submodule k (Vec k n))≤H from fun h ↦ proper (top_unique h))
  have lp : l p≠0 := fun h ↦ off (hyper.symm ▸ (show p∈l.ker from h))
  have lh {x : Vec k n} (hx : x∈H) : l x=0 := (show x∈l.ker from hyper ▸ hx)
  have diag (x : Vec k n) : x ⬝ᵥ hessian F a *ᵥ x=2*(c*(l x)^2) := by
    rw [←square,←cubicHessianMap_apply hom]
    exact (quadricHessian_spec (cubicPolar_homogeneous hom a)).2.2 x
  have bil (v w : Vec k n) : v ⬝ᵥ hessian F a *ᵥ w=2*c*l v*l w := by
    have sum := diag (v+w)
    rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
      (hessian_isSymm F a).dotProduct_mulVec_comm (x:=w) (y:=v),diag v,diag w,map_add] at sum
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    linear_combination sum
  obtain ⟨_,sh,_,L,f,Q,onto,active,sym,det,kernel,_,outputs⟩ := binary
  obtain ⟨s,fs⟩ : ∃ s : S, f s≠0 := by by_contra! van; exact active (LinearMap.ext van)
  obtain ⟨base,width⟩ := binaryTangent_restriction hom sh s L f Q onto sym det kernel fs outputs
  obtain ⟨t,nt,rank⟩ := restrictedPencil_rankGain (hessian F s.val) (hessian F p) (hessian_isSymm F s.val) S H base
  let h := s.val+t • p
  have eq : hessian F h=hessian F s.val+t • hessian F p := by simp only [h,←cubicHessianMap_apply hom,map_add,map_smul]
  rw [←eq,offCentre_restrictedRadical hom flag off] at rank
  have activeH : l h≠0 := by
    change l (s.val+t • p)≠0
    rw [map_add,map_smul,smul_eq_mul,lh (sh s.property),zero_add]
    exact mul_ne_zero nt lp
  let D := restrictedMatrixRadical (hessian F h) H
  have member : a∈D := by
    apply (mem_restrictedMatrixRadical _ _ _).mpr ⟨sh (flag.1 ha),?_⟩
    intro v hv
    change v ⬝ᵥ hessian F h *ᵥ a=0
    rw [cubicHessian_mul_swap hom,bil,lh hv,mul_zero,zero_mul]
  have hit : hessian F h *ᵥ a≠0 := by
    intro zero
    rw [cubicHessian_mul_swap hom] at zero
    have val := bil p h
    rw [zero,dotProduct_zero] at val
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (NeZero.ne (2:k)) nc) lp) activeH val.symm
  have line : k ∙ (hessian F h *ᵥ a)≤D.map (hessian F h).mulVecLin :=
    (Submodule.span_singleton_le_iff_mem ..).mpr (Submodule.mem_map_of_mem member)
  have one := Submodule.finrank_mono line
  rw [finrank_span_singleton hit] at one
  have large := restrictedMatrix_rank_lower (hessian F h) (hessian_isSymm F h) H
  change finrank k H-finrank k D+2*finrank k (D.map (hessian F h).mulVecLin)≤_ at large
  change finrank k H-finrank k S+(finrank k S-finrank k A)≤finrank k H-finrank k D at rank
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r⟩ := flag
  exact ⟨h,by omega⟩

/-- In the exceptional R=5 case of the quadric-span count in effective rank nine, the actual radical
polar proportional to y² and a single nonsingular binary output give
rank nine in the original coordinates. -/
theorem nineVariable_rankFiveHessian [Infinite k] (hom : F.IsHomogeneous 3) {A E S H : Submodule k (Vec k n)}
    (flag : normalFlag F A S H 5) (binary : oneBinaryOutput F E S H)
    (a : Vec k n) (ha : a∈A) (l : Vec k n →ₗ[k] k) (hyper : H=l.ker) (c : k) (nc : c≠0)
    (square : ∀ x : Vec k n, eval x (polar F a)=c*(l x)^2) : ∃ h, 9≤(hessian F h).rank :=
  oneBinaryOutput_squareRadical_hessianRank hom flag binary a ha l hyper c nc square

/-- In nine effective variables the radical of a rank-five transverse
quadric contains an actual nonvertex direction. Thus the proportionality
condition in the quadric-span count in effective rank nine automatically provides a nonzero square. -/
theorem nineVariable_rankFiveHessian_of_radicalSquares [Infinite k] (hom : F.IsHomogeneous 3) (essential : effective F=9)
    {A E S H : Submodule k (Vec k n)} (flag : normalFlag F A S H 5) (width : finrank k S+3=n)
    (binary : oneBinaryOutput F E S H) (l : Vec k n →ₗ[k] k) (hyper : H=l.ker)
    (squares : ∀ a∈A, ∃ c : k, ∀ x : Vec k n, eval x (polar F a)=c*(l x)^2) :
    ∃ h, 9≤(hessian F h).rank := by
  let V := (Fintype.linearCombination k (fun i ↦ pderiv i F)).ker
  have dim : effective F+finrank k V=n := (vertex_kernel_rank F).2
  rw [essential] at dim
  have ranks : finrank k A+5=finrank k S := by obtain ⟨_,_,_,_,_,_,_,_,_,_,d⟩ := flag; exact d
  have strict : finrank k V<finrank k A := by omega
  obtain ⟨a,ha,na⟩ : ∃ a∈A, polar F a≠0 := by
    by_contra! van
    have lower := Submodule.finrank_mono (show A≤V from fun a ha ↦ van a ha)
    exact (not_le_of_gt strict) lower
  obtain ⟨c,square⟩ := squares a ha
  have nc : c≠0 := by
    intro zero
    apply na
    apply MvPolynomial.funext
    intro x
    rw [square,zero,zero_mul,map_zero]
  exact nineVariable_rankFiveHessian hom flag binary a ha l hyper c nc square

end DimensionGrowth
