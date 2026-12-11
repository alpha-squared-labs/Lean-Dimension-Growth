/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointZeroSubspace
import Mathlib.FieldTheory.Finite.Basic

/-! The smallest Galois-stable geometric subspace containing the free
plane. Saturation of the mask and descent of the block are automatic.
Only vanishing of the cubic on this hull is needed for the direct
quadratic estimate. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

def endpointGaloisHull (E : Endpoint k n f t) : Submodule (Alg k) (Vec (Alg k) n) :=
  ⨆ σ : Alg k ≃ₐ[k] Alg k, geometricPlaneAction n σ (geometricEndpointFreePlane E)

theorem endpointGaloisHull_contains (E : Endpoint k n f t) : geometricEndpointFreePlane E ≤ endpointGaloisHull E := by
  let σ := AlgEquiv.refl (R := k) (A₁ := Alg k)
  have same : geometricPlaneAction n σ (geometricEndpointFreePlane E) = geometricEndpointFreePlane E := by
    apply SetLike.coe_injective
    change (fun z : Vec (Alg k) n ↦ z) '' _ = _
    exact Set.image_id _
  exact same ▸ (le_iSup (fun τ : Alg k ≃ₐ[k] Alg k ↦ geometricPlaneAction n τ (geometricEndpointFreePlane E)) σ)

theorem endpointAction_image (P : Submodule (Alg k) (Vec (Alg k) n)) (σ : Alg k ≃ₐ[k] Alg k) :
    (geometricPlaneAction n σ P : Set _) = extendVec (n := n) σ.toRingHom '' (P : Set _) := rfl

theorem endpointAction_comp (P : Submodule (Alg k) (Vec (Alg k) n)) (σ τ : Alg k ≃ₐ[k] Alg k) :
    geometricPlaneAction n σ (geometricPlaneAction n τ P) = geometricPlaneAction n (τ.trans σ) P := by
  apply SetLike.coe_injective
  rw [endpointAction_image,endpointAction_image,endpointAction_image,Set.image_image]
  rfl

theorem endpointGaloisHull_stable (E : Endpoint k n f t) (σ : Alg k ≃ₐ[k] Alg k) :
    extendVec (n := n) σ.toRingHom '' (endpointGaloisHull E : Set _) = (endpointGaloisHull E : Set _) := by
  let orbit (τ : Alg k ≃ₐ[k] Alg k) := geometricPlaneAction n τ (geometricEndpointFreePlane E)
  have surj : Function.Surjective (fun τ : Alg k ≃ₐ[k] Alg k ↦ τ.trans σ) := by
    intro γ
    exact ⟨γ.trans σ.symm,AlgEquiv.ext fun x ↦ σ.apply_symm_apply _⟩
  have stable : geometricPlaneAction n σ (endpointGaloisHull E) = endpointGaloisHull E := calc
    _ = ⨆ τ, geometricPlaneAction n σ (orbit τ) := (geometricPlaneAction n σ).map_iSup orbit
    _ = ⨆ τ, orbit (τ.trans σ) := iSup_congr fun τ ↦ endpointAction_comp _ σ τ
    _ = _ := surj.iSup_comp orbit
  rw [←endpointAction_image,stable]

/-- The original mask is invariant along the full rational hull even
when there are many conjugate free planes. -/
theorem endpointGaloisHull_mask (E : Endpoint k n f t) :
    ∀ w ∈ endpointGaloisHull E, ∀ x, x+w ∈ E.openSet ↔ x ∈ E.openSet := by
  let V : Submodule (Alg k) (Vec (Alg k) n) := {
    carrier := {w | ∀ (s : Alg k) x, x+s • w ∈ E.openSet ↔ x ∈ E.openSet}
    zero_mem' := by simp
    add_mem' := fun {u v} hu hv s x ↦ by rw [smul_add,←add_assoc,hv,hu]
    smul_mem' := fun a u hu s x ↦ by rw [smul_smul]; exact hu _ x }
  have le : endpointGaloisHull E ≤ V := by
    apply iSup_le
    intro σ w hw
    have laws := endpointPlaneLaws_conjugate E (geometricEndpointFreePlane E) (geometricEndpointFreePlane_laws E) σ
    intro s x
    exact laws.2.2 (s • w) ((geometricPlaneAction n σ (geometricEndpointFreePlane E)).smul_mem s hw) x
  intro w hw x
  simpa only [one_smul] using le hw (1:Alg k) x

/-- A single additional geometric test suffices for the original
four-normal transform. No adapted basis, Galois orbit bound or rank
stratification is required of the caller. -/
theorem fourNormalSingle_of_zeroGaloisHull (f b : ℕ) :
    ∃ (C : ℝ) (b' : ℕ), ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+4) f 4)
      (ψ : AddChar k ℂ), ψ ≠ 1 → ringChar k ≠ 2 → complexity E.openSet b →
      (∀ v, dimAtMost (singleEndpointIncidence E v) 2) →
      (∀ w ∈ endpointGaloisHull E, eval w (geometric E.F) = 0) →
      ∃ S : Set (Vec (Alg k) (f+4)), complexity S b' ∧ codimAtLeast S (f-4) ∧
        ∀ l, ‖E.original ψ 0 l false‖ ≤ C*residueSize k^(f+1) ∧ (¬ geomGrid S l → E.original ψ 0 l false = 0) := by
  obtain ⟨C,B,bound⟩ := fourNormalSingle_of_rationalZeroSubspace f b
  refine ⟨C,B,?_⟩
  intro k _ _ E ψ nontriv odd mask dim zero
  have descended := baseSpace_of_galoisStable (endpointGaloisHull E) (endpointGaloisHull_stable E)
  apply bound k E ψ nontriv odd mask dim
  refine ⟨planeFieldPoints k (endpointGaloisHull E),?_⟩
  rw [descended]
  exact ⟨endpointGaloisHull_contains E,zero,endpointGaloisHull_mask E⟩

/-- If two conjugates span the hull, the cubic vanishes there. This
also allows a longer orbit whose members all lie in the same sum. -/
theorem endpointGaloisHull_zero_of_twoConjugates (E : Endpoint k n f t)
    (odd : (2 : Alg k) ≠ 0) (σ : Alg k ≃ₐ[k] Alg k)
    (span : ∀ τ : Alg k ≃ₐ[k] Alg k, geometricPlaneAction n τ (geometricEndpointFreePlane E) ≤
      geometricEndpointFreePlane E ⊔ geometricPlaneAction n σ (geometricEndpointFreePlane E)) :
    ∀ w ∈ endpointGaloisHull E, eval w (geometric E.F) = 0 := by
  let U := geometricEndpointFreePlane E
  have laws := geometricEndpointFreePlane_laws E
  have second : endpointPlaneLaws E (geometricPlaneAction n σ U) :=
    endpointPlaneLaws_conjugate E U laws σ
  exact fun w hw ↦ (endpointSumOfFreePlanes E U _ laws second odd).1 w (iSup_le span hw)

/-- A direct finite-field bound for all orbits spanned by two of their
members, in particular for an orbit of size one or two. -/
theorem fourNormalSingle_of_twoGeneratingConjugates (f b : ℕ) :
    ∃ (C : ℝ) (b' : ℕ), ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+4) f 4)
      (ψ : AddChar k ℂ), ψ ≠ 1 → ringChar k ≠ 2 → complexity E.openSet b →
      (∀ v, dimAtMost (singleEndpointIncidence E v) 2) →
      (∃ σ : Alg k ≃ₐ[k] Alg k, ∀ τ : Alg k ≃ₐ[k] Alg k,
        geometricPlaneAction (f+4) τ (geometricEndpointFreePlane E) ≤
          geometricEndpointFreePlane E ⊔ geometricPlaneAction (f+4) σ (geometricEndpointFreePlane E)) →
      ∃ S : Set (Vec (Alg k) (f+4)), complexity S b' ∧ codimAtLeast S (f-4) ∧
        ∀ l, ‖E.original ψ 0 l false‖ ≤ C*residueSize k^(f+1) ∧
          (¬ geomGrid S l → E.original ψ 0 l false = 0) := by
  obtain ⟨C,B,bound⟩ := fourNormalSingle_of_zeroGaloisHull f b
  refine ⟨C,B,?_⟩
  rintro k _ _ E ψ nontriv odd mask dim ⟨σ,span⟩
  have two : (2:k) ≠ 0 := Ring.two_ne_zero odd
  apply bound k E ψ nontriv odd mask dim
  apply endpointGaloisHull_zero_of_twoConjugates E _ σ span
  simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr two

end DimensionGrowth
