/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarIsolatedContact
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarMidpointChange
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarMidpointChange
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGaussRelations

/-! The affine cone where both midpoint gradients vanish projects to
the original cubic's singular cone. For a smooth displacement an actual
coordinate of its gradient recovers the homogenizing coordinate linearly. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ} {F : Poly k n}

private theorem midpoint_critical_derivatives (hom : F.IsHomogeneous 3) (h : Vec k n) (z : Vec k (n+1))
    (atPoint : z∈fourPolarCommonCritical (midpoint F h 0) (midpoint F h 1)) :
    let y := z ∘ Fin.castAdd 1
    let t := z (Fin.last n)
    hessian F h *ᵥ y=0 ∧ ∀ i,gradientAt F y i+gradientAt F h i/4*t^2=0 := by
  intro y t
  have sep (i : Fin n) : i.castAdd 1 ≠ Fin.last n := Fin.castSucc_ne_last i
  have core (i : Fin n) (P : Poly k n) : pderiv (i.castAdd 1) (rename (Fin.castAdd 1) P) =
      rename (Fin.castAdd 1) (pderiv i P) := pderiv_rename (Fin.castAdd_injective n 1) i P
  have dt (i : Fin n) : pderiv (i.castAdd 1) ((X (Fin.last n) : Poly k (n+1))^2)=0 := by
    rw [pow_two,Derivation.leibniz,pderiv_X]
    simp [(sep i).symm]
  have polarRows : gradientAt (polar F h) y=hessian F h *ᵥ y := by
    funext i
    have e := secondPolarValue hom y (Pi.single i 1) h
    rw [eval_polar_eq_dot_gradient,cubicHessian_mul_swap hom y h] at e
    change Pi.single i 1 ⬝ᵥ gradientAt (polar F h) y=Pi.single i 1 ⬝ᵥ hessian F h *ᵥ y at e
    simpa only [single_dotProduct,one_mul] using e
  constructor
  · rw [←polarRows]
    funext i
    have van := atPoint.1.2 (i.castAdd 1)
    simp only [midpoint,Matrix.cons_val_zero,map_add,Derivation.leibniz,core,dt,pderiv_C,smul_zero,
      add_zero,eval_rename] at van
    exact van
  · intro i
    have van := atPoint.2.2 (i.castAdd 1)
    simpa only [midpoint,Matrix.cons_val_one,Matrix.cons_val_fin_one,map_add,Derivation.leibniz,core,dt,
      pderiv_linForm,smul_eq_mul,mul_zero,zero_mul,zero_add,add_zero,map_zero,map_mul,map_pow,eval_rename,eval_C,eval_X,
      gradientAt,y,t,mul_comm] using van

/-- In midpoint coordinates put `x = y - t h/2`. At a common critical
point, `x` is singular on the original cubic and `A(h)x = -t∇F(h)`.
This includes the whole hyperplane `t=0` and works in odd characteristic
different from three. -/
theorem fourPolar_midpointCommonCritical_dimension [NeZero (2:k)] [NeZero (3:k)] (hom : F.IsHomogeneous 3)
    (h : Vec k n) (nonzero : gradientAt F h≠0) :
    affineDim (fourPolarCommonCritical (midpoint F h 0) (midpoint F h 1))≤affineDim (singularCone F) := by
  obtain ⟨i,ng⟩ := Function.ne_iff.mp nonzero
  change gradientAt F h i≠0 at ng
  let L : Vec k (n+1) →ₗ[k] Vec k n := LinearMap.pi fun j ↦
    LinearMap.proj j.castSucc-(h j/2) • LinearMap.proj (Fin.last n)
  let A := (hessian F h).mulVecLin
  let T : Vec k n →ₗ[k] k := -(gradientAt F h i)⁻¹ • (LinearMap.proj i).comp A
  let J : Vec k n →ₗ[k] Vec k (n+1) := LinearMap.pi (Fin.lastCases T
    (fun j : Fin n ↦ LinearMap.proj j+(h j/2) • T))
  have coordinates (z : Vec k (n+1)) : L z=(z ∘ Fin.castAdd 1)+(-(z (Fin.last n)/2)) • h := by
    funext j
    change z j.castSucc-(h j/2)*z (Fin.last n)=z j.castSucc+(-(z (Fin.last n)/2))*h j
    ring
  have both {z} (mem : z∈fourPolarCommonCritical (midpoint F h 0) (midpoint F h 1)) :
      L z∈singularCone F ∧ T (L z)=z (Fin.last n) := by
    let y := z ∘ Fin.castAdd 1
    let t := z (Fin.last n)
    obtain ⟨ker,row⟩ := midpoint_critical_derivatives hom h z mem
    change hessian F h *ᵥ y=0 at ker
    have split : L z=y+(-(t/2)) • h := coordinates z
    have grad : gradientAt F (L z)=0 := by
      rw [split,cubicGradient_add hom,cubicGradient_smul hom,mulVec_smul,cubicHessian_mul_swap hom y h,ker,smul_zero,add_zero]
      funext j
      change gradientAt F y j+(-(t/2))^2*gradientAt F h j=0
      rw [show (-(t/2))^2*gradientAt F h j=gradientAt F h j/4*t^2 by
        have four : (4:k)≠0 := by rw [show (4:k)=(2:k)^2 by ring];exact pow_ne_zero _ (NeZero.ne _)
        field_simp [four,NeZero.ne (2:k)]; ring]
      exact row j
    have on := cubicEulerValue hom (L z)
    rw [grad,dotProduct_zero] at on
    refine ⟨⟨(mul_eq_zero.mp on.symm).resolve_left (NeZero.ne (3:k)),fun j ↦ congrFun grad j⟩,?_⟩
    change -(gradientAt F h i)⁻¹ * (hessian F h *ᵥ L z) i=t
    rw [split,mulVec_add,mulVec_smul,ker,zero_add,cubicHessian_mul_self hom]
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp [ng,NeZero.ne (2:k)]
  apply linearImage_dimension_le _ _ L J (fun z hz ↦ (both hz).1)
  intro z hz
  have recover := (both hz).2
  funext j
  cases j using Fin.lastCases with
  | last => simpa only [J,LinearMap.pi_apply,Fin.lastCases_last] using recover
  | cast j =>
    simp only [J,LinearMap.pi_apply,Fin.lastCases_castSucc]
    change L z j+(h j/2)*T (L z)=z j.castSucc
    rw [recover]
    change z j.castSucc-(h j/2)*z (Fin.last n)+(h j/2)*z (Fin.last n)=_
    abel

/-- The same dimension bound in the graph coordinates used by Poisson summation. -/
theorem fourPolar_endpointCommonCritical_dimension [NeZero (2:k)] [NeZero (3:k)]
    (hom : F.IsHomogeneous 3) (h : Vec k n) (regular : eval h F≠0 ∨ gradientAt F h≠0) :
    affineDim (fourPolarCommonCritical (fourPolarEndpointModel F h 0) (fourPolarEndpointModel F h 1))≤
      affineDim (singularCone F) := by
  have nonzero : gradientAt F h≠0 := by
    rcases regular with off|nh
    · intro zero
      have e := cubicEulerValue hom h
      rw [zero,dotProduct_zero] at e
      exact off ((mul_eq_zero.mp e.symm).resolve_left (NeZero.ne (3:k)))
    · exact nh
  let u := (2:k)⁻¹ • h
  let L := polarHomogeneousTranslation u
  let R := polarHomogeneousTranslation (-u)
  have sur : Function.Surjective L := fun x ↦ ⟨R x,by simpa only [neg_neg] using polarHomogeneousTranslation_neg (-u) x⟩
  have transfer (G : Poly k (n+1)) {x} (mem : x∈singularCone (linearPullback L G)) : L x∈singularCone G := by
    obtain ⟨on,orth⟩ := (singular_linearPullback_iff L G x).mp mem
    refine ⟨on,fun j ↦ ?_⟩
    have eq := orth (Pi.single j 1) (LinearMap.range_eq_top.mpr sur ▸ Submodule.mem_top)
    change Pi.single j 1 ⬝ᵥ gradientAt G (L x)=0 at eq
    simpa only [single_dotProduct,one_mul,gradientAt] using eq
  apply (linearImage_dimension_le (fourPolarCommonCritical (midpoint F h 0) (midpoint F h 1))
    (fourPolarCommonCritical (fourPolarEndpointModel F h 0) (fourPolarEndpointModel F h 1)) L R
    (fun _ hx ↦ And.intro (transfer _ hx.1) (transfer _ hx.2))
    (fun x _ ↦ polarHomogeneousTranslation_neg u x)).trans (fourPolar_midpointCommonCritical_dimension hom h nonzero)

end DimensionGrowth
