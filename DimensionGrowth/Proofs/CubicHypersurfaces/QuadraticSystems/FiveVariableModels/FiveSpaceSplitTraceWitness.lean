/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpacePolarTrace
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBadHyperplanes
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines

/-! The trace of two split factors contains the full geometric span
of the quadric flag. A retained hyperplane other than the geometric
tangent has a ground-field residual witness at every actual open point. -/

public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth

theorem baseSpace_intersection {k : Type} [Field k] {n : ℕ} (P Q : Submodule k (Vec k n)) :
    baseSpace (P ⊓ Q) = baseSpace P ⊓ baseSpace Q := by
  let ι := algebraMap k (Alg k)
  have mono {U V : Submodule k (Vec k n)} (le : U ≤ V) : baseSpace U ≤ baseSpace V :=
    Submodule.span_mono (Set.image_mono le)
  have sum : baseSpace (P ⊔ Q)=baseSpace P ⊔ baseSpace Q := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (mono le_sup_left) (mono le_sup_right))
    rintro _ ⟨x,mem,rfl⟩
    obtain ⟨v,vp,w,wq,rfl⟩ := Submodule.mem_sup.mp mem
    have add : extendVec ι (v+w) = extendVec ι v+extendVec ι w := funext fun i ↦ map_add .. 
    rw [show algebraMap k (Alg k)=ι from rfl,add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨v,vp,rfl⟩) (Submodule.subset_span ⟨w,wq,rfl⟩)
  apply Submodule.eq_of_le_of_finrank_eq (le_inf (mono inf_le_left) (mono inf_le_right))
  have g := Submodule.finrank_sup_add_finrank_inf_eq (baseSpace P) (baseSpace Q)
  rw [← sum,baseSpace_finrank,baseSpace_finrank,baseSpace_finrank] at g
  rw [baseSpace_finrank]
  have r := Submodule.finrank_sup_add_finrank_inf_eq P Q
  omega

/-- The kernel of a split quadratic Hessian is in both of its
ground-field linear factors. This includes a repeated factor. -/
theorem splitQuadric_kernelInFactors {k : Type} [Field k] [CharZero k] {n : ℕ} {P : Poly k n}
    (hom : P.IsHomogeneous 2) {a b x : Vec k n} (na : a ≠ 0) (nb : b ≠ 0) (factor : P=linForm a*linForm b)
    (zero : (quadricHessian k n P) *ᵥ x=0) : a ⬝ᵥ x=0 ∧ b ⬝ᵥ x=0 := by
  let M := quadricHessian k n P
  obtain ⟨_,rows,value⟩ := quadricHessian_spec hom
  have form (v : Vec k n) : eval x (linForm v)=v ⬝ᵥ x := by simp [linForm,dotProduct]
  have vanish : (a ⬝ᵥ x)*(b ⬝ᵥ x)=0 := by
    have diag := value x
    change x ⬝ᵥ (M *ᵥ x)=2*eval x P at diag
    rw [zero,dotProduct_zero,factor,map_mul,form,form] at diag
    exact (mul_eq_zero.mp diag.symm).resolve_left (NeZero.ne (2:k))
  have diff (i : Fin n) : (a i)*(b ⬝ᵥ x)+(a ⬝ᵥ x)*b i=0 := by
    have zi : (M i) ⬝ᵥ x=0 := congrFun zero i
    rw [← form,show linForm (M i)=pderiv i P from (rows i).symm,factor,pderiv_mul] at zi
    simpa only [pderiv_linForm,map_add,map_mul,eval_C,form,mul_comm,mul_left_comm] using zi
  rcases mul_eq_zero.mp vanish with az | bz
  · obtain ⟨j,nj⟩ := Function.ne_iff.mp na
    have eq := diff j
    rw [az,zero_mul,add_zero] at eq
    exact ⟨az,(mul_eq_zero.mp eq).resolve_left nj⟩
  · obtain ⟨j,nj⟩ := Function.ne_iff.mp nb
    have eq := diff j
    rw [bz,mul_zero,zero_add] at eq
    exact ⟨(mul_eq_zero.mp eq).resolve_right nj,bz⟩

/-- Scalar extension of the original joint trace of a split radical
polar contains S, including when S itself does not descend. -/
theorem normalFlag_splitPolarTraceContainsSpan {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (A : Submodule K (Vec K n)) {S H : Submodule (Alg K) (Vec (Alg K) n)} {R : ℕ}
    (flag : normalFlag (geometric F) (baseSpace A) S H R) {h a b : Vec K n} (mem : h ∈ A)
    (na : a ≠ 0) (nb : b ≠ 0) (factor : polar F h=linForm a*linForm b) :
    S ≤ baseSpace ((dotProductEquiv K _ a).ker ⊓ (dotProductEquiv K _ b).ker) := by
  let ι := algebraMap K (Alg K)
  let lift := extendVec (n:=n) ι
  have lifted {x : Vec K n} (nz : x ≠ 0) : lift x ≠ 0 := fun eq ↦ nz (funext fun i ↦
    ι.injective ((congrFun eq i).trans ι.map_zero.symm))
  have g : polar (geometric F) (lift h) = geometric (polar F h) := by
    simp only [geometric,polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map,lift,ι,extendVec]
  have split : polar (geometric F) (lift h) = linForm (lift a)*linForm (lift b) := by
    rw [g,factor]; simp [geometric,linForm,lift,extendVec,ι]
  have moved : lift h ∈ baseSpace A := Submodule.subset_span ⟨h,mem,rfl⟩
  rw [baseSpace_intersection,normalKernel_baseChange na,normalKernel_baseChange nb]
  intro x hx
  have zero := normalFlag_radicalHessian (hom.map ι) flag moved x hx
  rw [← cubicHessianMap_apply (hom.map ι)] at zero
  exact splitQuadric_kernelInFactors (cubicPolar_homogeneous (hom.map ι) (lift h)) (lifted na) (lifted nb) split zero

/-- When the joint trace is contained in the cubic, every point of a
retained hyperplane off that trace gives the polar needed by the square
residual. The tangent hyperplane itself can be excluded globally. -/
theorem normalFlag_openResidualWitness {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    {A S H : Submodule (Alg K) (Vec (Alg K) n)} {R : ℕ} (flag : normalFlag (geometric F) A S H R)
    (pos : 0 < R) (V W : Submodule K (Vec K n)) (sub : V ≤ W) (dim : finrank K V+1=finrank K W)
    (span : S ≤ baseSpace V) (van : ∀ x ∈ V, eval x F=0) (retained : ¬baseSpace W ≤ H) :
    ∀ s ∈ W, s ∉ V → ∃ x ∈ V, eval x (polar F s) ≠ 0 := by
  have trace : baseSpace V ≤ H := by
    by_contra off
    obtain ⟨x,hx,nz⟩ := normalFlag_groundProperTrace flag pos V span off
    exact nz (van _ hx)
  let T := W ⊓ rationalPart H
  have vt : V ≤ T := fun x hx ↦ ⟨sub hx,trace (Submodule.subset_span ⟨x,hx,rfl⟩)⟩
  have strict : T < W := lt_of_le_of_ne inf_le_left fun eq ↦ retained (Submodule.span_le.mpr (by
    rintro _ ⟨x,hx,rfl⟩
    exact (show x ∈ T from eq ▸ hx).2))
  have less := Submodule.finrank_lt_finrank_of_lt strict
  have low := Submodule.finrank_mono vt
  have same : V=T := Submodule.eq_of_le_of_finrank_eq vt (by omega)
  intro s sw out
  exact normalFlag_groundTraceWitness flag pos V span (fun mem ↦ out (same ▸ (show s ∈ T from ⟨sw,mem⟩)))

end DimensionGrowth
