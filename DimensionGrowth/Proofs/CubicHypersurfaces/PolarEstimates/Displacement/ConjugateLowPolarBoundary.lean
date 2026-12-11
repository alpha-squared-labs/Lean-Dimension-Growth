/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalIntersectionFlag
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftCriticalPolars
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.Algebra.FieldExtensions.ConjugateBoundaryFactors

/-! A low-rank direction on the quadric span, outside its radical,
is a vertex direction of the hyperplane section. For two conjugate
radicals this applies to every original displacement outside their
intersection, for either transverse rank. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The quadratic polar of a low-rank direction outside the radical
of the flag vanishes identically on its normal hyperplane. -/
theorem normalFlag_lowPolarOnHyperplane {k : Type} [Field k] [CharZero k] {n R : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    {u : Vec k n} (mem : u∈S) (outside : u∉A) (low : (hessian F u).rank ≤ 2) :
    ∀ x ∈ H, eval x (polar F u)=0 := by
  obtain ⟨_,sh,_,y,Q,ny,sym,hyper,grad,rad,_⟩ := flag
  obtain ⟨z,hz,nz⟩ : ∃ z ∈ S, z ⬝ᵥ Q *ᵥ u ≠ 0 := by
    by_contra! null
    exact outside ((Set.ext_iff.mp rad u).mpr ⟨mem,null⟩)
  let M := hessian F u
  let c := 2*(z ⬝ᵥ Q *ᵥ u)
  have nc : c≠0 := mul_ne_zero (by norm_num) nz
  have col : M *ᵥ z=c • y := (cubicHessian_mul_swap hom u z).trans (normalGradient_hessianPair hom sym grad hz mem)
  have ker {x : Vec k n} (hx : x∈H) : x ∈ (dotProductEquiv k (Fin n) (M *ᵥ z)).ker := by
    change (M *ᵥ z) ⬝ᵥ x=0
    rw [col,smul_dotProduct,smul_eq_mul,show y ⬝ᵥ x=0 from (Set.ext_iff.mp hyper x).mp hx,mul_zero]
  have iso : z ⬝ᵥ M *ᵥ z=0 := (dotProduct_comm _ _).trans (ker (sh hz))
  have active : M *ᵥ z≠0 := col ▸ smul_ne_zero nc ny
  have van := lowHessian_crossHyperplane M (hessian_isSymm F u) low z iso active
  intro x hx
  have quad := (quadricHessian_spec (cubicPolar_homogeneous hom u)).2.2 x
  change x ⬝ᵥ (cubicHessianMap F u) *ᵥ x=2*eval x (polar F u) at quad
  rw [cubicHessianMap_apply hom] at quad
  exact (mul_eq_zero.mp (quad.symm.trans (van x (ker hx) x (ker hx)))).resolve_left (by norm_num)

/-- An original vector outside the descended intersection misses
both conjugate radicals after scalar extension. -/
theorem conjugateRadicals_ground_outsideBoth {K : Type} [Field K] {n : ℕ} (I : Submodule K (Vec K n))
    (A A' : Submodule (Alg K) (Vec (Alg K) n)) (inter : baseSpace I=A ⊓ A')
    (σ : Alg K ≃ₐ[K] Alg K) (conj : extendVec (n:=n) σ.toRingHom '' (A : Set (Vec (Alg K) n)) = (A' : Set _))
    {u : Vec K n} (off : u∉I) :
    extendVec (algebraMap K (Alg K)) u∉A ∧ extendVec (algebraMap K (Alg K)) u∉A' := by
  have both := planeFieldPoints_conjugate A A' σ conj
  have no (on : u∈planeFieldPoints K A) : False := by
    have other : u∈planeFieldPoints K A' := both ▸ on
    have ground : u∈planeFieldPoints K (baseSpace I) := show extendVec (algebraMap K (Alg K)) u ∈ baseSpace I from inter ▸ ⟨on,other⟩
    have eq : planeFieldPoints K (baseSpace I)=I := planeFieldPoints_extension (L:=Alg K) I
    exact off (eq ▸ ground)
  exact ⟨no,fun on ↦ no (both ▸ (show u∈planeFieldPoints K A' from on))⟩

/-- An original low-rank displacement in the sum but outside the
intersection of the conjugate radicals belongs to the vertex of the
original hyperplane section. This is the intrinsic alpha-zero condition. -/
theorem conjugateRadicals_lowPolar_sectionVertex {K : Type} [Field K] [CharZero K] {n R : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (H I D : Submodule K (Vec K n))
    {A A' S : Submodule (Alg K) (Vec (Alg K) n)} (flag : normalFlag (geometric F) A S (baseSpace H) R)
    (cross : A' ≤ S)
    (inter : baseSpace I=A ⊓ A') (sum : baseSpace D=A ⊔ A') (σ : Alg K ≃ₐ[K] Alg K)
    (conj : extendVec (n:=n) σ.toRingHom '' (A : Set (Vec (Alg K) n)) = (A' : Set _))
    {u : Vec K n} (mem : u∈D) (off : u∉I) (low : (hessian F u).rank ≤ 2) :
    u ∈ sectionVertex F H := by
  let ι := algebraMap K (Alg K)
  let v := extendVec ι u
  have inD : v∈baseSpace D := Submodule.subset_span ⟨u,mem,rfl⟩
  have inside : v∈S := (show A ⊔ A' ≤ S from sup_le flag.1 cross) (sum ▸ inD)
  have out := (conjugateRadicals_ground_outsideBoth I A A' inter σ conj off).1
  have pol : polar (geometric F) v=MvPolynomial.map ι (polar F u) := by
    simp only [geometric,v,ι,polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map,extendVec]
  have rank : (hessian (geometric F) v).rank≤2 := by
    have homog : (geometric F).IsHomogeneous 3 := hom.map ι
    rw [← cubicHessianMap_apply homog]
    change (quadricHessian (Alg K) n (polar (geometric F) v)).rank≤2
    rw [quadricHessian_rank_effective (cubicPolar_homogeneous homog v),pol]
    change effective (MvPolynomial.map (algebraMap K (Alg K)) (polar F u)) ≤ 2
    rw [effective_baseChange,← quadricHessian_rank_effective (cubicPolar_homogeneous hom u)]
    exact (cubicHessianMap_apply hom u).symm ▸ low
  have hH : u∈planeFieldPoints K (baseSpace H) := flag.2.1 inside
  have hEq : planeFieldPoints K (baseSpace H)=H := planeFieldPoints_extension (L:=Alg K) H
  refine ⟨hEq ▸ hH,?_⟩
  intro x hx
  have hit : extendVec ι x∈baseSpace H := Submodule.subset_span ⟨x,hx,rfl⟩
  have van := normalFlag_lowPolarOnHyperplane (hom.map ι) flag inside out rank _ hit
  exact ι.injective ((MvPolynomial.map_eval ι x (polar F u)).trans ((pol ▸ van).trans ι.map_zero.symm))

end DimensionGrowth
