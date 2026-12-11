/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointContainingBlockPhase

/-! The full single-endpoint estimate when the geometric free plane is
contained in a ground-field block with quadratic slices. All geometric
incidence coordinates and the cross-rank estimates are derived. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem fourNormalSingle_containingQuadraticBlock (f h s b : ℕ) :
    ∃ (C : ℝ) (b' : ℕ), ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+4) f 4)
      (e : Vec k (f+4) ≃ₗ[k] (Vec k (f+h) × Vec k s))
      (R : Vec (Alg k) (f+4) ≃ₗ[Alg k] (Vec (Alg k) (f+h) × Vec (Alg k) s))
      (O : Set (Vec k s)) (A : Vec k s → Mat k (f+h)) (D : Vec k s → Vec k (f+h)) (G : Vec k s → k)
      (ψ : AddChar k ℂ),
      let ι := algebraMap k (Alg k)
      ψ ≠ 1 → ringChar k ≠ 2 → complexity E.openSet b → (∀ v, dimAtMost (singleEndpointIncidence E v) 2) →
      (∀ z, R (extendVec ι z) = (extendVec ι (e z).1,extendVec ι (e z).2)) →
      (∀ a, (R (E.frame.symm (a,0))).2 = 0) →
      (∀ (w : Vec (Alg k) (f+h)) (x : Vec k s), R.symm (w,extendVec ι x) ∈ E.openSet ↔ x ∈ O) →
      (∀ x ∈ O, (A x).IsSymm ∧ ∀ w : Vec (Alg k) (f+h), eval (R.symm (w,extendVec ι x)) (geometric E.F) =
        quad ((A x).map ι) w+dot (extendVec ι (D x)) w+ι (G x)) →
      ∃ S : Set (Vec (Alg k) (f+4)), complexity S b' ∧ codimAtLeast S (f-4) ∧
        ∀ l, ‖E.original ψ 0 l false‖ ≤ C*residueSize k^(f+1) ∧ (¬ geomGrid S l → E.original ψ 0 l false = 0) := by
  obtain ⟨C,b',bound⟩ := fourNormalSingle_quadraticFreePlane f h s b
  refine ⟨C,b',?_⟩
  intro k _ _ E e R O A D G ψ ι nontriv odd complexity dim over inside mask model
  have inv (a : Vec k (f+h)) (x : Vec k s) : R.symm (extendVec ι a,extendVec ι x) = extendVec ι (e.symm (a,x)) := by
    apply R.injective
    rw [R.apply_symm_apply,over,e.apply_symm_apply]
  apply bound k E e O A D G ψ nontriv odd complexity dim (fun a x ↦ ?_) (fun a x hx ↦ ?_) (fun x hx ↦ (model x hx).1)
    (endpointContainingBlock_phase E e R O A D G over inside (fun x hx w ↦ (mask w x).2 hx) (fun x hx ↦ (model x hx).2))
  · change extendVec ι (e.symm (a,x)) ∈ E.openSet ↔ _
    rw [←inv,mask]
  · apply ι.injective
    have extq : ι (quad (A x) a) = quad ((A x).map ι) (extendVec ι a) := by
      change ι (dot a (A x *ᵥ a)) = dot (extendVec ι a) ((A x).map ι *ᵥ extendVec ι a)
      rw [endpoint_extendDot]
      apply congrArg (dot (extendVec ι a))
      funext i
      exact ι.map_mulVec (A x) a i
    rw [show ι (eval (e.symm (a,x)) E.F) = eval (extendVec ι (e.symm (a,x))) (geometric E.F) from MvPolynomial.map_eval ..,
      ←inv,(model x hx).2,map_add,map_add,extq,endpoint_extendDot]

end DimensionGrowth
