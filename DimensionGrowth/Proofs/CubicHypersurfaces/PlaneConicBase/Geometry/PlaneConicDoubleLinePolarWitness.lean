/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicDoubleLineRadical
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineRestrictedPencil
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminant
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces

/-! A corank-two double-line flag with minimal section vertex has a
tangential polar that is nonsingular on its binary radical quotient. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem isotropic_mem_radical_of_rank_one {K : Type} [Field K] {n : ℕ} (Q : Mat K n)
    (sym : Q.IsSymm) (W : Submodule K (Vec K n)) (low : finrank K W≤finrank K (restrictedMatrixRadical Q W)+1)
    (x : Vec K n) (xw : x∈W) (iso : x ⬝ᵥ Q*ᵥx=0) : x∈restrictedMatrixRadical Q W := by
  let R := restrictedMatrixRadical Q W
  by_contra outside
  have span : R ⊔ K ∙ x=W := Submodule.eq_of_le_of_finrank_le
    (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem ..).mpr xw))
    ((Submodule.finrank_sup_span_singleton outside).symm ▸ low)
  apply outside
  refine (mem_restrictedMatrixRadical ..).mpr ⟨xw,?_⟩
  intro y yw
  obtain ⟨a,ar,b,bs,rfl⟩ := Submodule.mem_sup.mp (span.symm ▸ yw)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp bs
  have az := ((mem_restrictedMatrixRadical ..).mp ar).2 x xw
  rw [show dot x (Q*ᵥa)=a ⬝ᵥ Q*ᵥx from sym.dotProduct_mulVec_comm] at az
  change (a+c • x) ⬝ᵥ Q*ᵥx=0
  rw [add_dotProduct,smul_dotProduct,az,iso,smul_zero,add_zero]

private theorem low_binary_pencil_common_radical {K : Type} [Field K] [Infinite K] {n : ℕ}
    (T : Vec K n →ₗ[K] Mat K n) (sym : ∀ y,(T y).IsSymm) (H W U : Submodule K (Vec K n))
    (dim : finrank K U+2=finrank K W) (inc : ∀ y∈H,U≤restrictedMatrixRadical (T y) W)
    (never : ∀ y∈H,restrictedMatrixRadical (T y) W≠U) :
    ∃ x∈W,x∉U ∧ ∀ y∈H,x∈restrictedMatrixRadical (T y) W := by
  classical
  let R (y) := restrictedMatrixRadical (T y) W
  let size (j : ℕ) := ∃ y∈H,finrank K (R y)=j
  have found : ∃ j,size j := ⟨_,0,H.zero_mem,rfl⟩
  obtain ⟨p,ph,small⟩ := Nat.find_spec found
  have opt (y) (yh : y∈H) : finrank K (R p)≤finrank K (R y) := small ▸ Nat.find_min' found ⟨y,yh,rfl⟩
  have low (y) (yh : y∈H) : finrank K W≤finrank K (R y)+1 := by
    have strict := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (inc y yh) (Ne.symm (never y yh)))
    change finrank K U<finrank K (R y) at strict
    omega
  have outside : ¬(R p : Set (Vec K n))⊆(U : Set (Vec K n)) :=
    fun subset ↦ never p ph (le_antisymm subset (inc p ph))
  obtain ⟨x,xr,xu⟩ := Set.not_subset.mp outside
  have xw : x∈W := xr.1
  refine ⟨x,xw,xu,?_⟩
  intro y yh
  obtain ⟨s,_,gain⟩ := restrictedPencil_rankGain (T p) (T y) (sym p) (R p) W rfl
  have maxRank := opt _ (H.add_mem ph (H.smul_mem s yh))
  have add : T (p+s • y)=T p+s • T y := by simp
  change finrank K (R p)≤finrank K (restrictedMatrixRadical (T (p+s • y)) W) at maxRank
  rw [add] at maxRank
  have all : restrictedMatrixRadical (T y) (R p)=R p :=
    Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  apply isotropic_mem_radical_of_rank_one _ (sym y) W (low y yh) x xw
  exact ((mem_restrictedMatrixRadical ..).mp (all.symm ▸ xr)).2 x xr

private theorem sectionVertex_of_radical_and_value {K : Type} [Field K] [CharZero K] {n : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (H W : Submodule K (Vec K n)) (z : Vec K n)
    (span : W ⊔ K ∙ z=H) (x : Vec K n) (xh : x∈H) (rad : W≤restrictedMatrixRadical (hessian F x) H)
    (zero : eval z (polar F x)=0) : x∈sectionVertexSpace F H := by
  refine ⟨xh,?_⟩
  intro y yh
  obtain ⟨w,ww,t,ts,rfl⟩ := Submodule.mem_sup.mp (span.symm ▸ yh)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ts
  have norm := cubicPolar_homogeneous hom x
  have matrix : quadricHessian K n (polar F x)=hessian F x := cubicHessianMap_apply hom x
  have ⟨wh,pair⟩ := (mem_restrictedMatrixRadical ..).mp (rad ww)
  have diag := (quadricHessian_spec norm).2.2 w
  change w ⬝ᵥ quadricHessian K n (polar F x)*ᵥw=2*eval w (polar F x) at diag
  rw [matrix,show w ⬝ᵥ hessian F x*ᵥw=0 from pair w wh] at diag
  have root := (mul_eq_zero.mp diag.symm).resolve_left (two_ne_zero : (2:K)≠0)
  have ch : c • z∈H := span ▸ Submodule.mem_sup_right ((K ∙ z).smul_mem c (Submodule.mem_span_singleton_self z))
  rw [add_comm,quadric_normalIncrement norm,matrix,dotProduct_comm,
    show (c • z) ⬝ᵥ hessian F x*ᵥw=0 from pair _ ch,norm.eval_smul,zero,mul_zero,root,add_zero,add_zero]

private theorem radical_le_tangentialHessian {K : Type} [Field K] [CharZero K] {n s : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (W : Submodule K (Vec K n)) (flag : PlaneConicPolarRadicalFlag F W s)
    (u : Vec K n) (hu : u∈planeConicNormalKernel F) :
    W≤restrictedMatrixRadical (hessian F u) (planeConicHessianHyperplane F) := by
  let E := sectionVertexSpace F (planeConicHessianHyperplane F)
  by_cases he : u∈E
  · intro w ww
    refine (mem_restrictedMatrixRadical ..).mpr ⟨flag.le_hyperplane ww,?_⟩
    intro y yh
    change y ⬝ᵥ hessian F u*ᵥw=0
    rw [cubicHessian_mul_swap hom u w,hessian_doublePolar]
    exact polar_vanishes_on_subspace (F:=polar F u) he.2 yh w (flag.le_hyperplane ww)
  · exact (flag.radical u hu he).ge

/-- All tangential polars on the marked radical W factor through the
original normal quotient W/U, at every rank of the marked conic. -/
theorem planeConicFive_polarRadical_commonKernel {K : Type} [Field K] [CharZero K] {n s : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (W : Submodule K (Vec K n)) (flag : PlaneConicPolarRadicalFlag F W s)
    (y : Vec K n) (yh : y∈planeConicHessianHyperplane F) :
    planeConicNormalKernel F≤restrictedMatrixRadical (hessian F y) W := by
  intro u hu
  refine (mem_restrictedMatrixRadical ..).mpr ⟨flag.kernel_le hu,?_⟩
  intro w ww
  change w ⬝ᵥ hessian F y*ᵥu=0
  rw [(hessian_isSymm F y).dotProduct_mulVec_comm,cubicHessian_triple_swap hom y u w]
  exact ((mem_restrictedMatrixRadical ..).mp (radical_le_tangentialHessian F hom W flag u hu ww)).2 y yh

/-- The minimal section vertex forces an original tangential polar of
rank two on W/U, allowing arbitrary residual ternary and binary cubics. -/
theorem planeConicFive_doubleLine_polarWitness {K : Type} [Field K] [CharZero K] {n r : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 5 fun Q ↦ Q.vanishesOnPlaneConic r)
    (minimal : finrank K (sectionVertexSpace F (planeConicHessianHyperplane F))+5=n)
    (W : Submodule K (Vec K n)) (flag : PlaneConicPolarRadicalFlag F W 1) :
    ∃ y∈planeConicHessianHyperplane F,restrictedMatrixRadical (hessian F y) W=planeConicNormalKernel F := by
  let H := planeConicHessianHyperplane F
  let E := sectionVertexSpace F H
  let U := planeConicNormalKernel F
  obtain ⟨_,_,_,_,_,_,_,_,eu,uh,du,dh,_,_,_,_⟩ := planeConicFive_minimalKernelFrame F hom shape minimal
  change E≤U at eu
  change U≤H at uh
  change finrank K U+4=n at du
  change finrank K H+1=n at dh
  change finrank K E+5=n at minimal
  have dw := flag.codimension
  have killU := radical_le_tangentialHessian F hom W flag
  have inc := planeConicFive_polarRadical_commonKernel F hom W flag
  by_contra! never
  have mapH (y : Vec K n) : cubicHessianMap F y=hessian F y := cubicHessianMap_apply hom y
  obtain ⟨t,tw,tu,common⟩ := low_binary_pencil_common_radical (cubicHessianMap F)
    (fun y ↦ mapH y ▸ hessian_isSymm F y) H W U (by omega)
    (fun y yh ↦ mapH y ▸ inc y yh) (fun y yh ↦ mapH y ▸ never y yh)
  have killT : W≤restrictedMatrixRadical (hessian F t) H := by
    intro w ww
    refine (mem_restrictedMatrixRadical ..).mpr ⟨flag.le_hyperplane ww,?_⟩
    intro y yh
    have zero := ((mem_restrictedMatrixRadical ..).mp (common y yh)).2 w ww
    change w ⬝ᵥ cubicHessianMap F y*ᵥt=0 at zero
    rw [mapH,(hessian_isSymm F y).dotProduct_mulVec_comm,cubicHessian_triple_swap hom y t w] at zero
    exact zero
  obtain ⟨u,uu,ue⟩ := Set.not_subset.mp (show ¬(U:Set (Vec K n))⊆(E:Set (Vec K n)) from
    fun sub ↦ (by have := Submodule.finrank_mono (show U≤E from sub); omega))
  obtain ⟨z,zh,zw⟩ := Set.not_subset.mp (show ¬(H:Set (Vec K n))⊆(W:Set (Vec K n)) from
    fun sub ↦ (by have := Submodule.finrank_mono (show H≤W from sub); omega))
  have span : W ⊔ K ∙ z=H := Submodule.eq_of_le_of_finrank_eq
    (sup_le flag.le_hyperplane ((Submodule.span_singleton_le_iff_mem ..).mpr zh))
    ((Submodule.finrank_sup_span_singleton zw).trans (by omega))
  let f := dotProductEquiv K (Fin n) (gradientAt F z)
  have ev (h : Vec K n) : eval z (polar F h)=f h := (eval_polar_eq_dot_gradient ..).trans (dotProduct_comm ..)
  have nz : f u≠0 := fun zero ↦ ue (sectionVertex_of_radical_and_value F hom H W z span u (uh uu)
    (killU u uu) ((ev u).trans zero))
  let c := f t/f u
  have rad : W≤restrictedMatrixRadical (hessian F (t-c • u)) H := by
    intro w ww
    refine (mem_restrictedMatrixRadical ..).mpr ⟨flag.le_hyperplane ww,?_⟩
    intro y yh
    have lhs := ((mem_restrictedMatrixRadical ..).mp (killT ww)).2 y yh
    have rhs := ((mem_restrictedMatrixRadical ..).mp (killU u uu ww)).2 y yh
    change y ⬝ᵥ hessian F (t-c • u)*ᵥw=0
    simp only [←mapH,map_sub,map_smul,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    change y ⬝ᵥ cubicHessianMap F t*ᵥw-c*(y ⬝ᵥ cubicHessianMap F u*ᵥw)=0
    rw [mapH,mapH,show y ⬝ᵥ hessian F t*ᵥw=0 from lhs,show y ⬝ᵥ hessian F u*ᵥw=0 from rhs,mul_zero,sub_zero]
  have inside : t-c • u∈E := sectionVertex_of_radical_and_value F hom H W z span _
    (H.sub_mem (flag.le_hyperplane tw) (H.smul_mem c (uh uu))) rad (by
      rw [ev,map_sub,map_smul,smul_eq_mul,show c*f u=f t from div_mul_cancel₀ _ nz,sub_self])
  exact tu (by simpa using U.add_mem (eu inside) (U.smul_mem c uu))

end DimensionGrowth
