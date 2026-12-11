/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricVertexZeroDisplacement
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.FlagFieldsOfDefinition
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! Joint ground kernel of the displacement and tangent-frequency conditions
when the zero-centre scale varies freely in the four-normal frame. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.QuadricVertexZero
variable {k : Type} [Field k] {n N : ℕ}

theorem joint_kernel (T : (Vec k N × (k × Vec k 3)) ≃ₗ[k] Vec k n)
    (D : Vec k n →ₗ[k] Vec k N) (sur : Function.Surjective D) :
    ∃ S : Set (Vec (Alg k) (n+n)), complexity S ((n+n)+((n+n)+1)+1) ∧ codimAtLeast S (2*N) ∧
      ∀ z : Vec k (n+n),geomGrid S z ↔ D (front z)=0 ∧ planeBaseZeroFree T (back z)=0 := by
  let U := (T.toLinearMap.comp (LinearMap.inl k (Vec k N) (k × Vec k 3))).dualMap.comp
    (dotProductEquiv k (Fin n)).toLinearMap
  have onto : Function.Surjective U := by
    intro l
    let g := (l.comp (LinearMap.fst k (Vec k N) (k × Vec k 3))).comp T.symm.toLinearMap
    obtain ⟨w,hw⟩ := (dotProductEquiv k (Fin n)).surjective g
    refine ⟨w,?_⟩
    apply LinearMap.ext
    intro a
    change (dotProductEquiv k (Fin n) w) (T (a,0))=l a
    rw [hw]
    change l (T.symm (T (a,0))).1=l a
    rw [T.symm_apply_apply]
  let J := (D.comp (LinearMap.pi fun i ↦ LinearMap.proj (R:=k) (φ:=fun _ : Fin (n+n) ↦ k) (i.castAdd n))).prod
    (U.comp (LinearMap.pi fun i ↦ LinearMap.proj (R:=k) (φ:=fun _ : Fin (n+n) ↦ k) (i.natAdd n)))
  have test (z : Vec k (n+n)) : J z=(D (front z),planeBaseZeroFree T (back z)) := rfl
  have surJ : Function.Surjective J := by
    rintro ⟨a,l⟩
    obtain ⟨h,rfl⟩ := sur a
    obtain ⟨w,rfl⟩ := onto l
    refine ⟨Fin.append h w,?_⟩
    rw [test,show front (Fin.append h w)=h from funext (Fin.append_left h w),
      show back (Fin.append h w)=w from funext (Fin.append_right h w)]
    rfl
  have dim := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surJ,finrank_top,Module.finrank_prod,Subspace.dual_finrank_eq,finrank_fin_fun,finrank_fin_fun] at dim
  let S := planeFieldExtension (Alg k) J.ker
  refine ⟨S,quadricZeroCentre_linearSpace_complexity S,Or.inr ⟨by omega,?_⟩,?_⟩
  · rw [subspace_affineDim,show finrank (Alg k) S=finrank k J.ker from planeFieldExtension_finrank J.ker]
    exact_mod_cast (show finrank k J.ker≤n+n-2*N by omega)
  · intro z
    change z∈planeFieldPoints k S ↔ _
    rw [show planeFieldPoints k S=J.ker from planeFieldPoints_extension J.ker,LinearMap.mem_ker,test,Prod.mk_eq_zero]

theorem shift_zero_of_free [NeZero (2:k)] [NeZero (3:k)] (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4)
    (F : Poly k n) (hom : F.IsHomogeneous 3) (M : Mat k N) (sym : M.IsSymm)
    (B : Vec k 4 →ₗ[k] Vec k N) (C : Poly k 4) (ch : C.IsHomogeneous 3)
    (model : ∀ x t,eval (L.symm (x,t)) F=t 0*quad M x+t 0*dot x (B t)+eval t C)
    (h : Vec k n) (live : head L h≠0) (free : planeBaseZeroFree (boundaryFrame L) (gradientAt F h)=0) :
    shiftMap L M B h=0 := by
  funext i
  have atI := DFunLike.congr_fun free (Pi.single i 1)
  rw [free_gradient L F hom M sym B C ch model,single_dotProduct,one_mul] at atI
  exact (mul_eq_zero.mp atI).resolve_left live

end DimensionGrowth.QuadricVertexZero
