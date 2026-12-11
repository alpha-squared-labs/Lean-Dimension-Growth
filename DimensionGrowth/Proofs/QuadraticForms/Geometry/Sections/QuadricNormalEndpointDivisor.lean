/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricMarkedEndpointAdmissible
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayScaleMask
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.FlagFieldsOfDefinition
import all DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionCentre

/-! A nonempty pullback of an admissible hyperplane complement to the
ground normal plane contains a principal open of the prescribed degree.
The endpoint test itself stays the original hyperplane complement. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem normalEndpoint_rayDivisor {k : Type} [Field k] {n d : ℕ}
    {H : Submodule (Alg k) (Vec (Alg k) n)} {O : Set (Vec (Alg k) n)}
    (adm : admissibleOpen H O d) (N : Vec k 2 →ₗ[k] Vec k n) (M : MaskedRay.EndpointOpen k)
    (test : ∀ t,M.test t ↔ geomGrid O (N t)) (nonempty : ∃ t,M.test t) : MaskedRay.rayDivisor M d := by
  obtain ⟨_,V,_,cap,_,openEq,_⟩ := adm
  obtain ⟨v,yes⟩ := nonempty
  let K (U : Submodule (Alg k) (Vec (Alg k) n)) := (planeFieldPoints k U).comap N
  have mem (t : Vec k 2) : M.test t ↔ ∀ U∈V,t∉K U := by
    rw [test,openEq];rfl
  let U (i : Fin V.length) := V.get i
  have proper (i) : K (U i)≠⊤ := fun eq ↦ (mem v).mp yes (U i) (V.get_mem i) (eq ▸ Submodule.mem_top)
  choose f nz kill using fun i ↦ (K (U i)).exists_le_ker_of_lt_top (proper i).lt_top
  let e := dotProductEquiv k (Fin 2)
  let row i := e.symm (f i)
  have nonzero i : row i≠0 := e.symm.map_ne_zero_iff.mpr (nz i)
  let D := ∏ i,linForm (row i)
  have nd : D≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ linForm_nonzero (nonzero i))
  have hom : D.IsHomogeneous V.length := by
    simpa using IsHomogeneous.prod Finset.univ (fun i ↦ linForm (row i)) (fun _ ↦ 1) (fun i _ ↦ linForm_hom (row i))
  let pad : Poly k 2 := X 0 ^ (d-V.length)
  have powHom : pad.IsHomogeneous (d-V.length) := by simpa using (isHomogeneous_X k (0:Fin 2)).pow (d-V.length)
  refine ⟨D*pad,(Nat.add_sub_of_le cap) ▸ hom.mul powHom,mul_ne_zero nd (pow_ne_zero _ (X_ne_zero _)),?_⟩
  intro t hit
  rw [map_mul,mul_ne_zero_iff] at hit
  have every : ∀ i : Fin V.length,eval t (linForm (row i))≠0 := by
    have val := hit.1
    change eval t (∏ i,linForm (row i))≠0 at val
    simpa [map_prod,Finset.prod_ne_zero_iff] using val
  apply (mem t).mpr
  intro J hJ ht
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp hJ
  have h : t∈K (U i) := by change t∈K (V.get i);rwa [eq]
  have vanish : f i t=0 := kill i h
  apply every i
  calc
    eval t (linForm (row i)) = row i ⬝ᵥ t := by simp [linForm,dotProduct]
    _ = f i t := DFunLike.congr_fun (e.apply_symm_apply (f i)) t
    _ = 0 := vanish

end DimensionGrowth
