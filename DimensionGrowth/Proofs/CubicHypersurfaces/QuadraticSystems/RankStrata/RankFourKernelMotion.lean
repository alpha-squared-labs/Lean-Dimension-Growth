/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFourHessianCentres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars

/-! The rank-four kernel along an affine line of centres. If the same
boundary direction occurs twice, its Hessian must annihilate the
translation vector. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
  {A S H : Submodule k (Vec k n)}

omit [CharZero k] in
private theorem isotropicHyperplane_kernelDirection {D : Mat k n} (sym : D.IsSymm)
    (H : Submodule k (Vec k n)) (dim : finrank k H+1=n) (zero : ∀ z ∈ H, z ⬝ᵥ D *ᵥ z=0)
    {x v : Vec k n} (active : x ⬝ᵥ D *ᵥ x ≠ 0) (sing : v ⬝ᵥ D *ᵥ v=0)
    (orth : x ⬝ᵥ D *ᵥ v=0) : v ∈ H := by
  have out : x ∉ H := fun h ↦ active (zero x h)
  have cover : H ⊔ k ∙ x=⊤ := Submodule.eq_top_of_finrank_eq (by rw [Submodule.finrank_sup_span_singleton out,finrank_fin_fun,dim])
  obtain ⟨z,hz,w,hw,eq⟩ := Submodule.mem_sup.mp (show v ∈ H ⊔ k ∙ x from cover.symm ▸ Submodule.mem_top)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [← eq] at orth sing ⊢
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,dotProduct_smul,add_dotProduct,smul_dotProduct,
    smul_eq_mul,zero z hz,sym.dotProduct_mulVec_comm (x:=z) (y:=x)] at sing orth
  have killed : c^2*(x ⬝ᵥ D *ᵥ x)=0 := by linear_combination 2*c*orth - sing
  have nc : c=0 := pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp ((mul_eq_zero.mp killed).resolve_right active)
  simpa [nc] using hz

private theorem offCentre_orthogonal_mem_radical {R : ℕ} (hom : F.IsHomogeneous 3)
    (flag : normalFlag F A S H R) {x v : Vec k n} (out : x ∉ H) (hv : v ∈ S)
    (orth : ∀ t ∈ S, t ⬝ᵥ hessian F x *ᵥ v=0) : v ∈ A := by
  obtain ⟨y,Q,_,sym,hyper,grad,rad,_⟩ := flag.2.2.2
  have cross : x ⬝ᵥ y ≠ 0 := fun h ↦ out ((Set.ext_iff.mp hyper x).mpr ((dotProduct_comm _ _).trans h))
  apply (Set.ext_iff.mp rad v).mpr ⟨hv,?_⟩
  intro t ht
  have van := orth t ht
  rw [cubicHessian_triple_swap hom,normalGradient_hessianPair hom sym grad ht hv,dotProduct_smul,smul_eq_mul] at van
  exact (mul_eq_zero.mp ((mul_eq_zero.mp van).resolve_right cross)).resolve_left (by norm_num)

/-- A radical polar vanishing on H keeps all maximal-rank kernel
vectors in H. Its nonzero value at the centre forces at least one
such vector outside S under the rank-seven cap. -/
theorem rankFour_activeKernel_boundary (hom : F.IsHomogeneous 3)
    (flag : normalFlag F A S H 4) (width : finrank k S+3=n) {a x : Vec k n} (ha : a ∈ A)
    (zero : ∀ t ∈ H, t ⬝ᵥ hessian F a *ᵥ t = 0) (value : x ⬝ᵥ hessian F a *ᵥ x ≠ 0)
    (low : (hessian F x).rank ≤ 7) (maximal : ∀ z, (hessian F z).rank ≤ (hessian F x).rank) :
    ∃ v ∈ H, v ∉ S ∧ hessian F x *ᵥ v=0 ∧ v ∈ singularCone F := by
  obtain ⟨_,_,_,_,_,_,_,rank⟩ := flag.2.2.2
  let K := (hessian F x).mulVecLin.ker
  have out : x ∉ H := fun h ↦ value (zero x h)
  have proper : ¬ K ≤ S := by
    intro inside
    have sub : K ≤ A := fun v hv ↦ offCentre_orthogonal_mem_radical hom flag out (inside hv) (fun t _ ↦ by
      rw [show hessian F x *ᵥ v=0 from hv,dotProduct_zero])
    have dims := (hessian F x).mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun] at dims
    change (hessian F x).rank+finrank k K = n at dims
    have lower : finrank k A ≤ finrank k K := by omega
    have eq : K=A := Submodule.eq_of_le_of_finrank_le sub lower
    have vanish : hessian F x *ᵥ a=0 := (show a ∈ K from eq.symm ▸ ha)
    exact value (by rw [cubicHessian_mul_swap hom a x,vanish,dotProduct_zero])
  obtain ⟨v,hv,off⟩ := Set.not_subset.mp proper
  have sing := maximalHessian_kernelSingular hom x maximal hv
  have vH := isotropicHyperplane_kernelDirection (hessian_isSymm F a) H flag.2.2.1 zero value
    (v:=v) (by rw [cubicHessian_triple_swap hom,(cubicHessian_self_zero_iff hom v).mpr sing,dotProduct_zero])
    (by rw [cubicHessian_triple_swap hom,show hessian F x *ᵥ v=0 from hv,dotProduct_zero])
  exact ⟨v,vH,off,hv,sing⟩

/-- Two distinct translated centres with matching nonzero normal
class force the Hessian at the first kernel vector to kill the direction
of translation. The active radical image has dimension exactly one. -/
theorem rankFour_repeatedKernelClass (hom : F.IsHomogeneous 3) (flag : normalFlag F A S H 4)
    {a x x' s v w : Vec k n} {c : k} (ha : a ∈ A) (out : x ∉ H)
    (value : x ⬝ᵥ hessian F a *ᵥ x ≠ 0) (cap : (hessian F x).rank ≤ 7)
    (hs : s ∈ S) (nc : c ≠ 0) (centre : x'=x+c • s) (hv : v ∈ H) (same : w-v ∈ S)
    (kv : hessian F x *ᵥ v=0) (kw : hessian F x' *ᵥ w=0) : hessian F v *ᵥ s=0 := by
  let M := (hessian F x).mulVecLin
  let d := w-v
  have next : hessian F x'=hessian F x+c • hessian F s := by rw [centre]; simp only [← cubicHessianMap_apply hom,map_add,map_smul]
  have rel : hessian F x' *ᵥ d = -(c • (hessian F s *ᵥ v)) := by
    change hessian F x' *ᵥ (w-v)=_
    rw [Matrix.mulVec_sub,kw,zero_sub,next,Matrix.add_mulVec,Matrix.smul_mulVec,kv,zero_add]
  have out' : x' ∉ H := fun toH ↦ out (by rw [centre] at toH; simpa using H.sub_mem toH (H.smul_mem c (flag.2.1 hs)))
  obtain ⟨y,Q,_,sym,hyper,grad,_,_⟩ := flag.2.2.2
  have r : d ∈ A := by
    apply offCentre_orthogonal_mem_radical hom flag out' same
    intro t ht
    rw [rel,dotProduct_neg,dotProduct_smul,smul_eq_mul,cubicHessian_mul_swap hom s v,cubicHessian_triple_swap hom v t s,
      normalGradient_hessianPair hom sym grad ht hs,dotProduct_smul,smul_eq_mul,
      show v ⬝ᵥ y=0 from (dotProduct_comm _ _).trans ((Set.ext_iff.mp hyper v).mp hv),mul_zero,mul_zero,neg_zero]
  have shift : hessian F x' *ᵥ d = M d := by
    rw [next,Matrix.add_mulVec,Matrix.smul_mulVec,cubicHessian_mul_swap hom s d,normalFlag_radicalHessian hom flag r s hs,smul_zero,add_zero]
    rfl
  rw [shift,cubicHessian_mul_swap hom s v] at rel
  have orth : x ⬝ᵥ hessian F v *ᵥ s=0 := by
    rw [(hessian_isSymm F v).dotProduct_mulVec_comm,cubicHessian_mul_swap hom v x,kv,dotProduct_zero]
  have nx : x ⬝ᵥ M a ≠ 0 := by change x ⬝ᵥ hessian F x *ᵥ a ≠ 0; rwa [cubicHessian_mul_swap hom x a]
  have na : M a ≠ 0 := fun van ↦ nx (by rw [van,dotProduct_zero])
  have limit := normalFlag_offHessian_rank hom flag x out
  change 4+2*finrank k (A.map M) ≤ _ at limit
  have line : k ∙ M a = A.map M := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr (Submodule.mem_map_of_mem ha)) (by rw [finrank_span_singleton na]; omega)
  obtain ⟨b,eq⟩ := Submodule.mem_span_singleton.mp (show M d ∈ k ∙ M a from line.symm ▸ Submodule.mem_map_of_mem r)
  have bz := congrArg (fun z ↦ x ⬝ᵥ z) (eq.trans rel)
  simp only [dotProduct_smul,smul_eq_mul,dotProduct_neg,orth,mul_zero,neg_zero] at bz
  have bzero := (mul_eq_zero.mp bz).resolve_right nx
  rw [bzero,zero_smul] at eq
  have cancel : c • (hessian F v *ᵥ s)=0 := neg_eq_zero.mp (eq.trans rel).symm
  exact (smul_eq_zero.mp cancel).resolve_left nc

end DimensionGrowth
