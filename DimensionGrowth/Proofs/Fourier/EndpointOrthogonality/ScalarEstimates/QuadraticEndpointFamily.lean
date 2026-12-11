/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointGeometricSlice

/-! Uniform summation of the original rational Gaussian slices over
their parameters, using a possibly non-rational geometric incidence. -/

@[expose] public noncomputable section
open Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {f h m : ℕ}

/-- The geometric block identity and its free equations on a slice.
The data consist only of linear changes and polynomial equations. -/
def geometricQuadraticFibre (A : Mat k (f+h)) (v : Vec k (f+h)) (Y : Set (Vec (Alg k) h)) : Prop :=
  let ι := algebraMap k (Alg k)
  ∃ (e P : Vec (Alg k) (f+h) ≃ₗ[Alg k] (Vec (Alg k) f × Vec (Alg k) h))
    (M : Matrix (Fin f) (Fin h) (Alg k)) (D : Mat (Alg k) h),
    (∀ x y, P ((A.map ι) *ᵥ e.symm (x,y)) = (M *ᵥ y,Mᵀ *ᵥ x + D *ᵥ y)) ∧
    Y = endpointQuadraticFreeFibre M (P (extendVec ι v)).1

/-- In an incidence of total dimension at most d, original quadratic
slices contribute at most C q^(f+d). Both the isotropic coordinates
and the complementary block may vary geometrically with each slice.
An empty incidence gives zero exactly. -/
theorem quadraticEndpointFamily_bound (m h b d f : ℕ) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ), ψ ≠ 1 → ringChar k ≠ 2 →
      ∀ (Z : Set (Vec (Alg k) (m+h))) (O : Set (Vec k m)) (A : Vec k m → Mat k (f+h))
        (v : Vec k m → Vec k (f+h)) (c : Vec k m → k),
      complexity Z b → dimAtMost Z d →
      (∀ z ∈ O, (A z).IsSymm ∧ geometricQuadraticFibre (A z) (v z)
        {y | Fin.append (extendVec (algebraMap k (Alg k)) z) y ∈ Z}) →
      let S := ∑ z ∈ (Set.toFinite O).toFinset, ψ (c z) * phaseSum ψ Set.univ (fun a ↦ quad (A z) a+dot (v z) a)
      ‖S‖ ≤ C*residueSize k^(f+d) ∧ (Z = ∅ → S = 0) := by
  classical
  obtain ⟨C,global⟩ := endpointFibreWeightedSum m h b d f
  refine ⟨C,?_⟩
  intro k _ _ ψ nontriv odd Z O A v c hb hd geometry
  let ι := algebraMap k (Alg k)
  let gauss (z : Vec k m) := phaseSum ψ Set.univ (fun a ↦ quad (A z) a+dot (v z) a)
  let term (z : Vec k m) := if z ∈ O then ψ (c z)*gauss z else 0
  have formula : ∑ z ∈ (Set.toFinite O).toFinset, ψ (c z)*gauss z = ∑ z,term z := by
    simp only [term,←Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ ↦ rfl)
    ext; simp
  have charged (z : Vec k m) (nz : term z ≠ 0) :
      ∃ j ≤ d, geomGrid (endpointFibreStratum Z j) z ∧ ‖term z‖ ≤ residueSize k^(f+j) := by
    have inside : z ∈ O := by by_contra no; exact nz (ite_eq_right no)
    have ng : gauss z ≠ 0 := by intro zero; exact nz (by simp [term,inside,zero])
    obtain ⟨symm,e,P,M,D,blocks,eq⟩ := geometry z inside
    obtain ⟨inhabited,dim,amp⟩ := endpointQuadratic_geometricSlice ψ nontriv odd (A z) symm (v z) e P M D blocks ng
    let Y := {y | Fin.append (extendVec ι z) y ∈ Z}
    have stratum : geomGrid (endpointFibreStratum Z (h-M.rank)) z := by
      change Y.Nonempty ∧ affineDim Y = _
      rw [show Y = _ from eq]
      exact ⟨inhabited,dim⟩
    have small : dimAtMost Y d := by
      apply dimAtMost_subset (T := (fun v : Vec (Alg k) (m+h) ↦ v ∘ Fin.natAdd m) '' Z) ?_
        (coordinateImage_dimAtMost hd (Fin.natAdd m))
      intro x hx
      exact ⟨Fin.append (extendVec ι z) x,hx,funext (Fin.append_right (extendVec ι z) x)⟩
    have le := affineDim_le_of_dimAtMost small
    rw [show Y = _ from eq,dim] at le
    refine ⟨h-M.rank,by exact_mod_cast le,stratum,?_⟩
    simpa only [term,inside,ite_true,norm_mul,AddChar.norm_apply,one_mul,gauss] using amp
  change ‖∑ z ∈ (Set.toFinite O).toFinset,ψ (c z)*gauss z‖ ≤ _ ∧ (_ → (∑ z ∈ (Set.toFinite O).toFinset,ψ (c z)*gauss z) = 0)
  rw [formula]
  refine ⟨global k Z term hb hd charged,?_⟩
  intro empty
  apply Finset.sum_eq_zero
  intro z _
  by_contra nz
  obtain ⟨_,_,hs,_⟩ := charged z nz
  obtain ⟨x,hx⟩ := hs.1
  exact Set.notMem_empty _ (empty ▸ hx)

end DimensionGrowth
