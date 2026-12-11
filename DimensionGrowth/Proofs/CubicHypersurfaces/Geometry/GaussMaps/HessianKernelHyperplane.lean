/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.MaximalHessianKernel
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars

/-! In the rank-three branch, moving the centre by any point of the
quadric span keeps the normal quotient of the Hessian kernel fixed.
If a kernel vector were outside the distinguished hyperplane, two
singular lifts would differ by a radical vector, contradicting the
nonzero transverse form. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
  {A S H : Submodule k (Vec k n)}

/-- Every normal class represented in the kernel at an active point has
a representative in the kernel after an arbitrary translation along S. -/
theorem rankThree_translateKernel {x : Vec k n} (hom : F.IsHomogeneous 3)
    (flag : normalFlag F A S H 3) (width : finrank k S+3=n) (out : x ∉ H)
    (active : 2 ≤ finrank k (A.map (hessian F x).mulVecLin))
    (maximal : ∀ z, (hessian F z).rank ≤ 7) {v : Vec k n}
    (kernel : v ∈ (hessian F x).mulVecLin.ker) {s : Vec k n} (hs : s ∈ S) :
    ∃ w ∈ (hessian F (x+s)).mulVecLin.ker, w-v ∈ S ∧ w ∈ singularCone F := by
  let B := hessian F x
  let B' := hessian F (x+s)
  let D := A.map B.mulVecLin
  let W := coordinateAnnihilator D
  have plus : B' = B + hessian F s := by simp only [B',B,← cubicHessianMap_apply hom,map_add]
  have same (a) (ha : a ∈ A) : B' *ᵥ a = B *ᵥ a := by
    rw [plus,Matrix.add_mulVec,cubicHessian_mul_swap hom s a,normalFlag_radicalHessian hom flag ha s hs,add_zero]
  have common : A.map B'.mulVecLin = D := by
    ext z
    exact ⟨fun ⟨a,ha,e⟩ ↦ ⟨a,ha,(same a ha).symm.trans e⟩,
      fun ⟨a,ha,e⟩ ↦ ⟨a,ha,(same a ha).trans e⟩⟩
  have outside : x+s ∉ H := fun h ↦ out (by simpa only [add_sub_cancel_right] using H.sub_mem h (flag.2.1 hs))
  have active' : 2 ≤ finrank k (A.map B'.mulVecLin) := common.symm ▸ active
  have lower := normalFlag_offHessian_rank hom flag (x+s) outside
  change 3+2*finrank k (A.map B'.mulVecLin) ≤ B'.rank at lower
  have seven : B'.rank=7 := le_antisymm (show B'.rank ≤ 7 from maximal _) (by omega)
  have inW : S ≤ W := by
    intro z hz
    apply (mem_coordinateAnnihilator D z).mpr
    rintro _ ⟨a,ha,rfl⟩
    change z ⬝ᵥ hessian F x *ᵥ a = 0
    rw [cubicHessian_triple_swap hom,cubicHessian_mul_swap hom z a,normalFlag_radicalHessian hom flag ha z hz,dotProduct_zero]
  have kerW {L : Mat k n} (sym : L.IsSymm) (im : A.map L.mulVecLin = D) : L.mulVecLin.ker ≤ W := by
    intro z hz
    apply (mem_coordinateAnnihilator D z).mpr
    rw [← im]
    rintro _ ⟨a,_,rfl⟩
    change z ⬝ᵥ L *ᵥ a = 0
    rw [sym.dotProduct_mulVec_comm,show L *ᵥ z=0 from hz,dotProduct_zero]
  have span : S ⊔ B'.mulVecLin.ker = W := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le inW (kerW (hessian_isSymm F _) common))
    have big : S < S ⊔ B'.mulVecLin.ker := lt_of_le_of_ne le_sup_left (by
      intro eq
      exact rankThree_activeKernel_not_le hom flag width outside active' seven (eq ▸ le_sup_right))
    have inc := Submodule.finrank_lt_finrank_of_lt big
    have dims := coordinateAnnihilator_rank D
    change 2 ≤ finrank k D at active
    change finrank k D+finrank k W=n at dims
    change finrank k W ≤ finrank k (S ⊔ B'.mulVecLin.ker : Submodule k (Vec k n))
    omega
  have mem : v ∈ S ⊔ B'.mulVecLin.ker := span.symm ▸ kerW (hessian_isSymm F x) rfl kernel
  obtain ⟨t,ht,w,hw,eq⟩ := Submodule.mem_sup.mp mem
  refine ⟨w,hw,?_,maximalHessian_kernelSingular hom (x+s) (fun z ↦ seven ▸ maximal z) hw⟩
  rw [← eq,show w-(t+w) = -t by abel]
  exact S.neg_mem ht

/-- Under a global rank-seven cap, the whole Hessian kernel at every
active point off H lies in H, including its nontrivial normal class. -/
theorem rankThree_activeKernel_le_hyperplane {x : Vec k n} (hom : F.IsHomogeneous 3)
    (flag : normalFlag F A S H 3) (width : finrank k S+3=n) (out : x ∉ H)
    (active : 2 ≤ finrank k (A.map (hessian F x).mulVecLin))
    (maximal : ∀ z, (hessian F z).rank ≤ 7) : (hessian F x).mulVecLin.ker ≤ H := by
  obtain ⟨y,Q,_,sym,hyper,grad,rad,rank⟩ := flag.2.2.2
  obtain ⟨s,hs,na⟩ := Set.not_subset.mp (show ¬S ≤ A from fun h ↦ by have := Submodule.finrank_mono h; omega)
  obtain ⟨z,hz,nonzero⟩ : ∃ z ∈ S, z ⬝ᵥ Q *ᵥ s ≠ 0 := by
    by_contra! van
    exact na ((Set.ext_iff.mp rad s).mpr ⟨hs,van⟩)
  have lower := normalFlag_offHessian_rank hom flag x out
  have seven : (hessian F x).rank=7 := (maximal _).antisymm (by omega)
  intro v hv
  by_contra outer
  obtain ⟨w,hw,hwv,wsing⟩ := rankThree_translateKernel hom flag width out active maximal hv hs
  have vsing := maximalHessian_kernelSingular hom x (fun z ↦ seven ▸ maximal z) hv
  have diff := normalFlag_singularDifference hom flag vsing wsing outer hwv
  have vanish : z ⬝ᵥ hessian F (x+s) *ᵥ (w-v) = 0 := by
    rw [cubicHessian_triple_swap hom,cubicHessian_mul_swap hom z (w-v),
      normalFlag_radicalHessian hom flag diff z hz,dotProduct_zero]
  have kill : z ⬝ᵥ hessian F (x+s) *ᵥ v = 0 := by
    rw [Matrix.mulVec_sub,dotProduct_sub,show hessian F (x+s) *ᵥ w = 0 from hw,dotProduct_zero] at vanish
    simpa using vanish
  have add : hessian F (x+s)=hessian F x+hessian F s := by simp only [← cubicHessianMap_apply hom,map_add]
  rw [add,Matrix.add_mulVec,show hessian F x *ᵥ v = 0 from hv,zero_add,
    cubicHessian_mul_swap hom s v,cubicHessian_triple_swap hom v z s,
    normalGradient_hessianPair hom sym grad hz hs,dotProduct_smul,smul_eq_mul] at kill
  have orth := (mul_eq_zero.mp kill).resolve_left (mul_ne_zero (by norm_num) nonzero)
  exact outer ((Set.ext_iff.mp hyper v).mpr ((dotProduct_comm _ _).trans orth))

end DimensionGrowth
