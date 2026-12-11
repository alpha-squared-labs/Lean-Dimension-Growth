/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputClassification
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-! A two-dimensional pencil of tangential binary quadrics with a
common root has generators zw and w². Both coefficient and normal
coordinates are restrictions of linear maps on the original space. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

omit [CharZero k] in
private theorem binaryBasisAt {t : Vec k 2} (nt : t≠0) :
    ∃ T : Mat k 2, T.col 0=t ∧ T.det≠0 := by
  by_cases first : t 0=0
  · have last : t 1≠0 := fun z ↦ nt (funext fun i ↦ by fin_cases i <;> assumption)
    exact ⟨!![t 0,1;t 1,0],funext (fun i ↦ by fin_cases i <;> rfl),by simpa [Matrix.det_fin_two] using last⟩
  · exact ⟨!![t 0,0;t 1,1],funext (fun i ↦ by fin_cases i <;> rfl),by simpa [Matrix.det_fin_two] using first⟩

omit [CharZero k] in
private theorem binaryRelativeQuad (T : Mat k 2) (a : Vec k 3) (x : Vec k 2) :
    quad (binarySymmetricEntries a) (T *ᵥ x) =
      (binarySymmetricChange T *ᵥ a) 0*(x 0)^2+
      2*(binarySymmetricChange T *ᵥ a) 1*x 0*x 1+
      (binarySymmetricChange T *ᵥ a) 2*(x 1)^2 := by
  rw [binarySymmetricChange_apply]
  simp [quad,dot,binarySymmetricEntries,mulVec,dotProduct,Matrix.col,Fin.sum_univ_two]
  ring

omit [CharZero k] in
/-- In these coordinates L=(z,w) and V=(u,v). Every tangential polar
on H equals u(s)zw+v(s)w², with both pairs of coordinates surjective
on their respective original spaces. -/
theorem sharedRootBinaryOutput_coordinates_of_odd [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {S H : Submodule k (Vec k n)} (output : sharedRootBinaryOutput F S H) :
    ∃ L V : Vec k n →ₗ[k] Vec k 2, Function.Surjective (L.comp H.subtype) ∧
      Function.Surjective (V.comp S.subtype) ∧ (∀ x : H, L x.val=0 ↔ x.val ∈ S) ∧
      (∀ s : S, V s.val=0 ↔ s.val ∈ sectionVertexSpace F H) ∧
      ∀ (s : S) (x : H), eval x.val (polar F s.val)=
        V s.val 0*L x.val 0*L x.val 1+V s.val 1*(L x.val 1)^2 := by
  obtain ⟨P,rank,t,nt,root⟩ := output
  obtain ⟨T,first,det⟩ := binaryBasisAt nt
  let e := T.toLinearEquiv' (T.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr det))
  let L := e.symm.toLinearMap.comp P.normal
  have normal (x : H) : T *ᵥ L x=P.normal x := e.apply_symm_apply (P.normal x)
  let change := binarySymmetricChange T
  have inject : Function.Injective change.mulVec :=
    Matrix.mulVec_injective_of_det_ne_zero ((binarySymmetricChange_det T).symm ▸ pow_ne_zero 3 det)
  let d := change.mulVecLin.comp P.output
  have missing (s : S) : d s 0=0 := by
    change (binarySymmetricChange T *ᵥ P.output s) 0=0
    rw [binarySymmetricChange_apply]
    change T.col 0 ⬝ᵥ binarySymmetricEntries (P.output s) *ᵥ T.col 0=0
    rw [first]
    exact root s
  let U := (!![0,1,0;0,0,(2:k)⁻¹] : Matrix (Fin 2) (Fin 3) k).mulVecLin.comp d
  have entry (s : S) : U s=![d s 1,(2:k)⁻¹*d s 2] := by
    ext i
    fin_cases i <;> simp [U,mulVec,dotProduct,Fin.sum_univ_three]
  have kernel (s : S) : U s=0 ↔ P.output s=0 := by
    constructor
    · intro zero
      have m := congrFun ((entry s).symm.trans zero) 0
      have l : (2:k)⁻¹*d s 2=0 := congrFun ((entry s).symm.trans zero) 1
      have z := (mul_eq_zero.mp l).resolve_left (inv_ne_zero (NeZero.ne (2:k)))
      apply inject
      rw [change.mulVec_zero]
      change d s=0
      exact funext (fun i ↦ by fin_cases i; exact missing s; exact m; exact z)
    · intro zero
      have z : d s=0 := by change change *ᵥ P.output s=0; rw [zero,change.mulVec_zero]
      rw [entry,z]
      ext i; fin_cases i <;> simp
  have ku : U.ker=P.output.ker := Submodule.ext kernel
  have onto : Function.Surjective U := by
    apply LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)
    rw [finrank_fin_fun]
    have du := U.finrank_range_add_finrank_ker
    rw [ku] at du
    have dp := P.output.finrank_range_add_finrank_ker
    omega
  obtain ⟨L₀,l⟩ := L.exists_extend
  obtain ⟨V₀,u⟩ := U.exists_extend
  have extL (x : H) : L₀ x.val=L x := DFunLike.congr_fun l x
  have extU (s : S) : V₀ s.val=U s := DFunLike.congr_fun u s
  refine ⟨L₀,V₀,l ▸ e.symm.surjective.comp P.normal_surjective,u ▸ onto,?_,?_,?_⟩
  · intro x
    rw [extL]
    exact (e.symm.map_eq_zero_iff).trans (P.normal_kernel x)
  · intro s
    rw [extU,kernel,P.output_kernel]
  · intro s x
    rw [extU,extL,entry]
    have diag : x.val ⬝ᵥ hessian F s.val *ᵥ x.val=2*eval x.val (polar F s.val) := by
      rw [← cubicHessianMap_apply hom]
      exact (quadricHessian_spec (cubicPolar_homogeneous hom s.val)).2.2 _
    have h := diag.symm.trans (P.tensor s x x)
    change 2*eval x.val (polar F s.val)=quad (binarySymmetricEntries (P.output s)) (P.normal x) at h
    rw [← normal,binaryRelativeQuad] at h
    change 2*eval x.val (polar F s.val)=d s 0*(L x 0)^2+2*d s 1*L x 0*L x 1+d s 2*(L x 1)^2 at h
    rw [missing,zero_mul,zero_add] at h
    change eval x.val (polar F s.val)=d s 1*L x 0*L x 1+(2:k)⁻¹*d s 2*(L x 1)^2
    field_simp [NeZero.ne (2:k)]
    linear_combination h

theorem sharedRootBinaryOutput_coordinates {F : Poly k n} (hom : F.IsHomogeneous 3)
    {S H : Submodule k (Vec k n)} (output : sharedRootBinaryOutput F S H) :
    ∃ L V : Vec k n →ₗ[k] Vec k 2, Function.Surjective (L.comp H.subtype) ∧
      Function.Surjective (V.comp S.subtype) ∧ (∀ x : H, L x.val=0 ↔ x.val ∈ S) ∧
      (∀ s : S, V s.val=0 ↔ s.val ∈ sectionVertexSpace F H) ∧
      ∀ (s : S) (x : H), eval x.val (polar F s.val)=
        V s.val 0*L x.val 0*L x.val 1+V s.val 1*(L x.val 1)^2 :=
  sharedRootBinaryOutput_coordinates_of_odd hom output

end DimensionGrowth
