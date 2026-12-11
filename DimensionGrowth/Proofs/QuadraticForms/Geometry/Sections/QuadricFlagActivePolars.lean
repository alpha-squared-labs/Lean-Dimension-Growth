/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.HyperplanePolarDeterminant
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.Algebra.MvPolynomial.Funext

/-! The active radical directions of a quadric flag give actual
homogeneous equations on the three-dimensional normal quotient. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:k)] {n R : ℕ}

theorem normalFlag_radicalHessian {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) {a : Vec k n} (ha : a ∈ A) :
    ∀ u ∈ S, hessian F a *ᵥ u = 0 := by
  obtain ⟨sub,_,_,y,Q,_,sym,_,grad,rad,_⟩ := flag
  have ann := ((Set.ext_iff.mp rad a).mp ha).2
  intro u hu
  rw [cubicHessian_mul_swap hom,normalGradient_hessianPair hom sym grad hu (sub ha),
    show u ⬝ᵥ Q *ᵥ a = 0 from ann u hu,mul_zero,zero_smul]

theorem normalFlag_radicalPolar_quotient [Infinite k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) {a : Vec k n} (ha : a ∈ A)
    {m : ℕ} (L : Vec k n →ₗ[k] Vec k m) (ker : L.ker = S) (onto : Function.Surjective L) :
    ∃ P : Poly k m, P.IsHomogeneous 2 ∧ (∀ x, eval (L x) P = eval x (polar F a)) ∧
      (polar F a ≠ 0 → P ≠ 0) := by
  obtain ⟨J,inv⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let P := linearPullback J (polar F a)
  have polarHom := cubicPolar_homogeneous hom a
  have value (z : Vec k n) : z ⬝ᵥ hessian F a *ᵥ z = 2*eval z (polar F a) := by
    rw [← cubicHessianMap_apply hom]
    exact (quadricHessian_spec polarHom).2.2 z
  have values (x : Vec k n) : eval (L x) P = eval x (polar F a) := by
    let z := J (L x)
    let u := x-z
    have lx : L z = L x := DFunLike.congr_fun inv _
    have hu : u ∈ S := by rw [← ker]; exact show L (x-z) = 0 by rw [map_sub,lx,sub_self]
    have zero := normalFlag_radicalHessian hom flag ha u hu
    have cross : u ⬝ᵥ hessian F a *ᵥ z = 0 := (hessian_isSymm F a).dotProduct_mulVec_comm.trans
      (by rw [zero,dotProduct_zero])
    have quadEq : z ⬝ᵥ hessian F a *ᵥ z = x ⬝ᵥ hessian F a *ᵥ x := by
      conv_rhs => rw [show x = z+u by dsimp [u]; abel]
      rw [mulVec_add,zero,add_zero,add_dotProduct,cross,add_zero]
    rw [value,value] at quadEq
    exact (eval_linearPullback ..).trans (mul_left_cancel₀ (NeZero.ne (2:k)) quadEq)
  refine ⟨P,homogeneous_linearPullback J polarHom,values,fun nz zero ↦ nz (MvPolynomial.funext fun x ↦ ?_)⟩
  rw [← values,zero,map_zero,map_zero]

/-- If the original radical is larger than the full vertex, the
off-hyperplane singular points project into a proper quadric in the normal quotient. -/
theorem normalFlag_projectedSingular_quadric [Infinite k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (active : n < effective F + finrank k A) {m : ℕ} (L : Vec k n →ₗ[k] Vec k m)
    (ker : L.ker = S) (onto : Function.Surjective L) :
    ∃ P : Poly k m, P.IsHomogeneous 2 ∧ P ≠ 0 ∧ L '' singularCone F ⊆ {z | eval z P=0} := by
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have dim : effective F + finrank k D.ker = n := (vertex_kernel_rank F).2
  obtain ⟨a,ha,nz⟩ : ∃ a ∈ A, polar F a ≠ 0 := by
    by_contra! zero
    exact (Nat.not_lt_of_ge (Submodule.finrank_mono (show A ≤ D.ker from fun a ha ↦ zero a ha)))
      (show finrank k D.ker < finrank k A by omega)
  obtain ⟨P,hP,val,nonzero⟩ := normalFlag_radicalPolar_quotient hom flag ha L ker onto
  refine ⟨P,hP,nonzero nz,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [Set.mem_ofPred_eq,val,eval_polar_eq_dot_gradient,show gradientAt F x = 0 from funext hx.2]
  exact dotProduct_zero _

/-- At transverse rank four, eight effective variables force an active
radical equation. Its zero set has at most two affine normal parameters. -/
theorem normalFlag_maximalComponents_rankFour [IsAlgClosed k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H 4) (essential : 8 ≤ effective F)
    (span : finrank k S+3=n) {d : ℕ} (ambient : d+4=n) (dim : affineDim (singularCone F)=d) :
    ∀ Z, maxSingularComponent F Z → Z ⊆ (H : Set _) := by
  have rk := S.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at rk
  let b := finBasisOfFinrankEq k (Vec k n ⧸ S) (show finrank k (Vec k n ⧸ S) = 3 by omega)
  let L := b.equivFun.toLinearMap.comp S.mkQ
  have ker : L.ker=S := by
    ext x
    change b.equivFun (S.mkQ x) = 0 ↔ x ∈ S
    rw [b.equivFun.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero S
  obtain ⟨y,_,_,_,hyper,_,_,rank⟩ := flag.2.2.2
  obtain ⟨P,_,nz,cover⟩ := normalFlag_projectedSingular_quadric hom flag (by omega) L ker
    (b.equivFun.surjective.comp S.mkQ_surjective)
  have image := (affineDim_mono ((Set.image_mono (Set.sdiff_subset : singularCone F \ (H:Set _) ⊆ _)).trans cover)).trans
    (affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=2) nz))
  have bound := (normalFlag_singularOff_dimension hom flag L ker).trans (add_le_add_left image _)
  apply maximalSingularComponent_subset_of_offDimension hyper dim (by omega : 2 + finrank k A < d)
  exact_mod_cast bound

end DimensionGrowth
