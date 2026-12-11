/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointFreePhase
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointQuadraticTrace

/-! A direct finite-field four-normal estimate for quadratic
ground-field blocks and geometric free variables inside them.
The hypotheses identify polynomial phases and incidence sets,
including on singular rank strata. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {f h : ℕ}

/-- A geometric presentation of the actual ground-field quadratic slice
with its proposed residual incidence. -/
def quadraticFreePhaseChart (A : Mat k (f+h)) (v : Vec k (f+h)) (Y : Set (Vec (Alg k) h)) : Prop :=
  let ι := algebraMap k (Alg k)
  ∃ (e : Vec (Alg k) (f+h) ≃ₗ[Alg k] (Vec (Alg k) f × Vec (Alg k) h))
    (C : Vec (Alg k) h → Vec (Alg k) f) (g : Vec (Alg k) h → Alg k),
      (∀ a y, quad (A.map ι) (e.symm (a,y))+dot (extendVec ι v) (e.symm (a,y)) = dot a (C y)+g y) ∧
      Y = {y | C y = 0}

/-- If the ground-field block is quadratic and its geometric free phase
has the original incidence fibres, the normalized estimate holds in odd
characteristic, with one constant before the field, polynomial and mask.
The ground field need not have an isotropic plane of dimension f. -/
theorem fourNormalSingle_quadraticFreePlane (f h s b : ℕ) :
    ∃ (C : ℝ) (b' : ℕ), ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+4) f 4)
      (e : Vec k (f+4) ≃ₗ[k] (Vec k (f+h) × Vec k s)) (O : Set (Vec k s)) (A : Vec k s → Mat k (f+h))
      (D : Vec k s → Vec k (f+h)) (G : Vec k s → k) (ψ : AddChar k ℂ), ψ ≠ 1 → ringChar k ≠ 2 →
      complexity E.openSet b → (∀ v, dimAtMost (singleEndpointIncidence E v) 2) →
      (∀ a x, geomGrid E.openSet (e.symm (a,x)) ↔ x ∈ O) →
      (∀ a x, x ∈ O → eval (e.symm (a,x)) E.F = quad (A x) a+dot (D x) a+G x) →
      (∀ x ∈ O, (A x).IsSymm) →
      (∀ l : Vec k (f+4),
        let ι := algebraMap k (Alg k)
        let V := normalCovector E.frame (extendVec ι l)
        ∃ J : Vec (Alg k) ((s+1)+h) ≃ₗ[Alg k] Vec (Alg k) (4+1),
          ∀ z ∈ quadraticScalarMask O, quadraticFreePhaseChart (quadraticScalarMatrix A z)
            (quadraticScalarLinear D (normalCovector e l) z)
            {y | J (Fin.append (extendVec ι z) y) ∈ singleEndpointIncidence E V}) →
      ∃ S : Set (Vec (Alg k) (f+4)), complexity S b' ∧ codimAtLeast S (f-4) ∧
        ∀ l, ‖E.original ψ 0 l false‖ ≤ C*residueSize k^(f+1) ∧ (¬ geomGrid S l → E.original ψ 0 l false = 0) := by
  classical
  obtain ⟨B,cx⟩ := singleEndpointIncidence_complexity (f+4) f 4 b
  obtain ⟨C,bound⟩ := quadraticEndpointFamily_bound (s+1) h (((s+1)+h)+B) 2 f
  obtain ⟨b',support⟩ := singleEndpoint_supportGeometry f 4
  refine ⟨C,b',?_⟩
  intro k _ _ E e O A D G ψ nontriv odd mask dim grid model symm charts
  obtain ⟨S,complex,cod,keep⟩ := support k E
  refine ⟨S,complex,cod,?_⟩
  intro l
  let ι := algebraMap k (Alg k)
  let V := normalCovector E.frame (extendVec ι l)
  let X := singleEndpointIncidence E V
  obtain ⟨J,cj⟩ := charts l
  let Z := J ⁻¹' X
  have cz : complexity Z (((s+1)+h)+B) := complexity_linearPullback J.toLinearMap (cx k E mask V)
  have dz : dimAtMost Z 2 := dimAtMost_of_affineDim_le _ ((linearImage_dimension_le X Z J.toLinearMap J.symm.toLinearMap
    (fun _ h ↦ h) (fun z _ ↦ J.symm_apply_apply z)).trans (affineDim_le_of_dimAtMost (d := 2) (dim V)))
  let c := quadraticScalarConstant G (tangentCovector e l)
  let a := quadraticScalarMatrix A
  let v := quadraticScalarLinear D (normalCovector e l)
  obtain ⟨amp,cancel⟩ := bound k ψ nontriv odd Z (quadraticScalarMask O) a v c cz dz fun z hz ↦ by
    obtain ⟨j,C',g,form,eq⟩ := cj z hz
    have sa : (a z).IsSymm := (symm (front z) hz.2).smul _
    exact ⟨sa,eq ▸ geometricQuadraticFibre_of_freePhase (a z) sa (v z) j C' g (Ring.two_ne_zero odd) form⟩
  rw [singleEndpoint_quadraticOriginalTrace E e O A D G grid model ψ l]
  constructor
  · rw [norm_mul,norm_inv,Complex.norm_natCast]
    change (residueSize k)⁻¹ * _ ≤ _
    have pos : 0 < residueSize k := Nat.cast_pos.mpr Fintype.card_pos
    apply (mul_le_mul_of_nonneg_left amp (inv_nonneg.mpr pos.le)).trans
    exact le_of_eq (by field_simp; ring)
  · intro outside
    have empty : Z = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun z hz ↦ outside (keep _ ⟨J z,hz⟩))
    rw [cancel empty,mul_zero]

end DimensionGrowth
