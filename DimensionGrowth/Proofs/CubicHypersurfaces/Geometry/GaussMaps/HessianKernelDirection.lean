/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.HessianKernelHyperplane
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars

/-! The normal class of a rank-seven kernel is fixed. If two proposed
classes have a nonzero image under a radical Hessian, one can avoid both
by choosing the centre outside two hyperplanes. Three distinct isotropic
classes on H/S force every radical quadric to vanish on H/S. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
  {A S H : Submodule k (Vec k n)}

private theorem threeIsotropicClasses {M : Mat k n} (sym : M.IsSymm)
    (inside : S ≤ H) (width : finrank k S+2=finrank k H) (ann : S ≤ M.mulVecLin.ker)
    {u v w : Vec k n} (hu : u ∈ H) (hv : v ∈ H) (hw : w ∈ H)
    (nu : u ∉ S) (nv : v ∉ S ⊔ k ∙ u) (wu : w ∉ S ⊔ k ∙ u) (wv : w ∉ S ⊔ k ∙ v)
    (qu : u ⬝ᵥ M *ᵥ u=0) (qv : v ⬝ᵥ M *ᵥ v=0) (qw : w ⬝ᵥ M *ᵥ w=0) :
    ∀ z ∈ H, z ⬝ᵥ M *ᵥ u = 0 := by
  let U := S ⊔ k ∙ u
  have cover : U ⊔ k ∙ v = H := Submodule.eq_of_le_of_finrank_le
    (sup_le (sup_le inside ((Submodule.span_singleton_le_iff_mem ..).mpr hu)) ((Submodule.span_singleton_le_iff_mem ..).mpr hv))
    (by rw [Submodule.finrank_sup_span_singleton nv,show finrank k U = finrank k S+1 from Submodule.finrank_sup_span_singleton nu]; omega)
  have rep (z) (hz : z ∈ H) : ∃ t ∈ S, ∃ c d : k, z=t+c • u+d • v := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (show z ∈ U ⊔ k ∙ v from cover.symm ▸ hz)
    obtain ⟨t,ht,e,he,rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp he
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hb
    exact ⟨t,ht,c,d,rfl⟩
  have ortho (t) (ht : t ∈ S) (b : Vec k n) : t ⬝ᵥ M *ᵥ b = 0 := by
    rw [sym.dotProduct_mulVec_comm,show M *ᵥ t=0 from ann ht,dotProduct_zero]
  obtain ⟨t,ht,c,d,eq⟩ := rep w hw
  have nc : c ≠ 0 := by
    intro z
    apply wv
    rw [eq,z,zero_smul,add_zero]
    exact Submodule.add_mem_sup ht (Submodule.mem_span_singleton.mpr ⟨d,rfl⟩)
  have nd : d ≠ 0 := by
    intro z
    apply wu
    rw [eq,z,zero_smul,add_zero]
    exact Submodule.add_mem_sup ht (Submodule.mem_span_singleton.mpr ⟨c,rfl⟩)
  have cross : u ⬝ᵥ M *ᵥ v=0 := by
    rw [eq] at qw
    simp only [Matrix.mulVec_add,Matrix.mulVec_smul,show M *ᵥ t=0 from ann ht,zero_add,dotProduct_add,
      add_dotProduct,smul_dotProduct,dotProduct_smul,smul_eq_mul,ortho t ht,qu,qv,
      sym.dotProduct_mulVec_comm (x:=v) (y:=u),mul_zero,zero_add,add_zero] at qw
    apply (mul_eq_zero.mp (show (2*c*d)*(u ⬝ᵥ M *ᵥ v)=0 by linear_combination qw)).resolve_left
    exact mul_ne_zero (mul_ne_zero (by norm_num) nc) nd
  intro z hz
  obtain ⟨s,hs,a,b,rfl⟩ := rep z hz
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,ortho s hs,qu,
    sym.dotProduct_mulVec_comm (x:=v) (y:=u),cross,mul_zero,add_zero]

omit [CharZero k] in
private theorem kernelPair_radicalTest (hom : F.IsHomogeneous 3) {x v : Vec k n}
    (mem : v ∈ (hessian F x).mulVecLin.ker) (a : Vec k n) :
    x ⬝ᵥ hessian F a *ᵥ v = 0 := by
  rw [cubicHessian_triple_swap hom,show hessian F x *ᵥ v=0 from mem,dotProduct_zero]

private theorem kernelClass_avoid {u x v a : Vec k n} (hom : F.IsHomogeneous 3)
    (flag : normalFlag F A S H 3) (ha : a ∈ A)
    (outside : v ∉ S) (kernel : v ∈ (hessian F x).mulVecLin.ker)
    (test : x ⬝ᵥ hessian F a *ᵥ u ≠ 0) : v ∉ S ⊔ k ∙ u := by
  rintro mem
  obtain ⟨s,hs,b,hb,eq⟩ := Submodule.mem_sup.mp mem
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
  have nc : c ≠ 0 := fun z ↦ outside (by simpa only [← eq,z,zero_smul,add_zero] using hs)
  have van := kernelPair_radicalTest hom kernel a
  rw [← eq,Matrix.mulVec_add,normalFlag_radicalHessian hom flag ha s hs,zero_add,Matrix.mulVec_smul,
    dotProduct_smul,smul_eq_mul] at van
  exact test ((mul_eq_zero.mp van).resolve_left nc)

/-- Under the rank-seven cap there is a nonzero class of H/S killed
by all the original Hessians at radical directions. Thus this normal
line is common to every active centre. -/
theorem rankThree_commonNormalDirection [IsAlgClosed k] (hom : F.IsHomogeneous 3)
    (essential : effective F=8) (flag : normalFlag F A S H 3) (width : finrank k S+3=n)
    (maximal : ∀ z, (hessian F z).rank ≤ 7) :
    ∃ u ∈ H, u ∉ S ∧ ∀ a ∈ A, hessian F a *ᵥ u=0 := by
  obtain ⟨_,_,_,_,_,_,_,rank⟩ := flag.2.2.2
  have witness (P : Poly k n) (nz : P ≠ 0) :
      ∃ x ∉ H, eval x P ≠ 0 ∧ ∃ v ∈ H, v ∉ S ∧ v ∈ (hessian F x).mulVecLin.ker ∧ v ∈ singularCone F := by
    obtain ⟨x,out,e,active,low⟩ := normalFlag_twoActiveHessian_onOpen hom flag (by omega) nz
    have seven : (hessian F x).rank=7 := (maximal _).antisymm low
    obtain ⟨v,hv,off⟩ := Set.not_subset.mp (rankThree_activeKernel_not_le hom flag width out active seven)
    exact ⟨x,out,e,v,rankThree_activeKernel_le_hyperplane hom flag width out active maximal hv,off,hv,
      maximalHessian_kernelSingular hom x (fun z ↦ seven ▸ maximal z) hv⟩
  let test (a v : Vec k n) := linForm (hessian F a *ᵥ v)
  have value (x a v : Vec k n) : eval x (test a v)= x ⬝ᵥ hessian F a *ᵥ v := by
    simpa [test,linForm,dotProduct] using dotProduct_comm (hessian F a *ᵥ v) x
  have nonzero (a v : Vec k n) (h : hessian F a *ᵥ v ≠ 0) : test a v ≠ 0 := by
    intro zero
    apply h
    funext i
    have vanish := value (Pi.single i 1) a v
    rw [zero,map_zero,single_one_dotProduct] at vanish
    exact vanish.symm
  by_contra! none
  obtain ⟨x,out,_,u,hu,nu,ku,su⟩ := witness 1 one_ne_zero
  obtain ⟨a,ha,mu⟩ := none u hu nu
  obtain ⟨z,_,ez,v,hv,off,kv,sv⟩ := witness (test a u) (nonzero a u mu)
  have nv := kernelClass_avoid hom flag ha off kv ((value z a u) ▸ ez)
  obtain ⟨b,hb,mv⟩ := none v hv off
  obtain ⟨z',_,ez',w,hw,off',kw,sw⟩ := witness (test a u * test b v) (mul_ne_zero (nonzero a u mu) (nonzero b v mv))
  rw [map_mul] at ez'
  have wu := kernelClass_avoid hom flag ha off' kw ((value z' a u) ▸ left_ne_zero_of_mul ez')
  have wv := kernelClass_avoid hom flag hb off' kw ((value z' b v) ▸ right_ne_zero_of_mul ez')
  have quad (t) (ht : t ∈ singularCone F) : t ⬝ᵥ hessian F a *ᵥ t = 0 := by
    rw [cubicHessian_triple_swap hom, (cubicHessian_self_zero_iff hom t).mpr ht,dotProduct_zero]
  have hdim := flag.2.2.1
  have cross := threeIsotropicClasses (hessian_isSymm F a) flag.2.1 (by omega)
    (show S ≤ (hessian F a).mulVecLin.ker from normalFlag_radicalHessian hom flag ha)
    hu hv hw nu nv wu wv (quad u su) (quad v sv) (quad w sw)
  let D := (dotProductEquiv k (Fin n) (hessian F a *ᵥ u)).ker
  have span : H ⊔ k ∙ x = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [Submodule.finrank_sup_span_singleton out,finrank_fin_fun,hdim])
  have full : ⊤ ≤ D := by
    rw [← span]
    apply sup_le (fun t ht ↦ (dotProduct_comm _ _).trans (cross t ht))
    exact (Submodule.span_singleton_le_iff_mem ..).mpr ((dotProduct_comm _ _).trans (kernelPair_radicalTest hom ku a))
  exact mu (dotProduct_eq_zero _ fun t ↦ full (Submodule.mem_top (x:=t)))

end DimensionGrowth
