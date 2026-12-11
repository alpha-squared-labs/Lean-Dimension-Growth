/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricGroundVertexFrame
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointFactorSection
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! All prescribed geometric endpoint factors are constant along the
ground directions contained in the geometric normal span. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:Alg k)]
variable {n N R : ℕ} {F : Poly k n} {H : Submodule k (Vec k n)} {A S : Submodule (Alg k) (Vec (Alg k) n)}

theorem quadricFlag_groundEndpoint_normalMask (hom : F.IsHomogeneous 3) (full : effective F=n)
    (flag : normalFlag (geometric F) A S (baseSpace H) R) (width : finrank (Alg k) S+3=n)
    (D : Submodule k (Vec k n)) (inH : D≤H) (inside : baseSpace D≤S) {m : ℕ}
    (L : Vec k n ≃ₗ[k] Vec k N × Vec k m) (kernel : ∀ x,x∈D ↔ (L x).2=0) :
    ∃ O : Set (Vec k m), {x | geomGrid (quadricEndpointOpen (geometric F) A (baseSpace H) R) x}={x | (L x).2∈O} := by
  let η := algebraMap k (Alg k)
  let lift := extendVec (n:=n) η
  have eff := (effective_baseChange (E:=Alg k) F).trans full
  let P := quadricEndpointOpen (geometric F) A (baseSpace H) R
  have invariant (x d : Vec k n) (hd : d∈D) : lift (x+d)∈P ↔ lift x∈P := by
    have ext {W : Submodule k (Vec k n)} {u : Vec k n} (hu : u∈W) : lift u∈baseSpace W :=
      Submodule.subset_span ⟨u,hu,rfl⟩
    have add : lift (x+d)=lift x+lift d := funext (fun i ↦ η.map_add _ _)
    have hH := ext (inH hd)
    have inS := inside (ext hd)
    have test (J : Submodule (Alg k) (Vec (Alg k) n)) (rad : finrank (Alg k) A=3)
        (dim : finrank (Alg k) J+1=n) (factor : ∀ a∈A,∀ z∈J,eval z (polar (geometric F) a)=0)
        (σ : Alg k ≃ₐ[k] Alg k) :
        lift x+lift d∈extendVec σ.toRingHom '' (J : Set _) ↔ lift x∈extendVec σ.toRingHom '' (J : Set _) := by
      have j := quadricRadical_factor_contains_flagSpan (hom.map _) eff flag width rad J dim factor flag inS
      have fixed : extendVec σ.toRingHom (lift d)=lift d := funext (fun i ↦ σ.commutes _)
      exact Submodule.add_mem_iff_left (geometricPlaneAction n σ J) (show lift d∈geometricPlaneAction n σ J from ⟨lift d,j,fixed⟩)
    rw [add]
    constructor <;> rintro ⟨off,more⟩
    · exact ⟨fun h ↦ off ((baseSpace H).add_mem h hH),fun J rk rad dim ne factor σ ↦
        fun h ↦ more J rk rad dim ne factor σ ((test J rad dim factor σ).mpr h)⟩
    · exact ⟨fun h ↦ off ((Submodule.add_mem_iff_left _ hH).mp h),fun J rk rad dim ne factor σ ↦
        fun h ↦ more J rk rad dim ne factor σ ((test J rad dim factor σ).mp h)⟩
  refine ⟨{t | lift (L.symm (0,t))∈P},?_⟩
  ext x
  let u := L.symm (0,(L x).2)
  have flat : x-u∈D := (kernel _).mpr (by simp [u,map_sub])
  have same := invariant u (x-u) flat
  rw [add_sub_cancel] at same
  exact same

end DimensionGrowth
