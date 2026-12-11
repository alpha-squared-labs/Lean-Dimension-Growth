/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointQuadraticBlock

/-! The exact decomposition of the one-scalar transform when a
ground-field slice is quadratic. Scalar, offset, mask and the
original frequency are all retained. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {n f t m s : ℕ}

def quadraticScalarMask (O : Set (Vec k s)) : Set (Vec k (s+1)) :=
  {z | z (Fin.last s) ≠ 0 ∧ front z ∈ O}

def quadraticScalarMatrix (A : Vec k s → Mat k m) (z : Vec k (s+1)) : Mat k m :=
  z (Fin.last s) • A (front z)

def quadraticScalarLinear (D : Vec k s → Vec k m) (v : Vec k m) (z : Vec k (s+1)) : Vec k m :=
  z (Fin.last s) • D (front z)+v

def quadraticScalarConstant (G : Vec k s → k) (v : Vec k s) (z : Vec k (s+1)) : k :=
  z (Fin.last s)*G (front z)+dot v (front z)

theorem singleEndpoint_quadraticOriginalTrace (E : Endpoint k n f t)
    (e : Vec k n ≃ₗ[k] (Vec k m × Vec k s)) (O : Set (Vec k s)) (A : Vec k s → Mat k m)
    (D : Vec k s → Vec k m) (G : Vec k s → k)
    (mask : ∀ a x, geomGrid E.openSet (e.symm (a,x)) ↔ x ∈ O)
    (model : ∀ a x, x ∈ O → eval (e.symm (a,x)) E.F = quad (A x) a + dot (D x) a + G x)
    (ψ : AddChar k ℂ) (l : Vec k n) :
    E.original ψ 0 l false = (Fintype.card k:ℂ)⁻¹ *
      ∑ z ∈ (Set.toFinite (quadraticScalarMask O)).toFinset,
        ψ (quadraticScalarConstant G (tangentCovector e l) z) *
        phaseSum ψ Set.univ (fun a ↦ quad (quadraticScalarMatrix A z) a+
          dot (quadraticScalarLinear D (normalCovector e l) z) a) := by
  classical
  rw [singleEndpoint_original_normalization]
  apply congrArg (fun u : ℂ ↦ (Fintype.card k:ℂ)⁻¹*u)
  let payload (z : Vec k (s+1)) := ψ (quadraticScalarConstant G (tangentCovector e l) z) *
    phaseSum ψ Set.univ (fun a ↦ quad (quadraticScalarMatrix A z) a+dot (quadraticScalarLinear D (normalCovector e l) z) a)
  have grid : ∑ z ∈ (Set.toFinite (quadraticScalarMask O)).toFinset,payload z =
      ∑ z, if z ∈ quadraticScalarMask O then payload z else 0 := by
    rw [←Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ ↦ rfl)
    ext z
    exact (Set.Finite.mem_toFinset _).trans ⟨fun hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,
      fun hz ↦ (Finset.mem_filter.mp hz).2⟩
  rw [grid,←(Fin.snocEquiv (fun _ : Fin (s+1) ↦ k)).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  have first (x : Vec k s) : front (Fin.snoc x b : Vec k (s+1)) = x := funext fun _ ↦ Fin.snoc_castSucc ..
  have active (x : Vec k s) : Fin.snoc x b ∈ quadraticScalarMask O ↔ b ≠ 0 ∧ x ∈ O := by
    change _ ≠ 0 ∧ front (Fin.snoc x b : Vec k (s+1)) ∈ O ↔ _
    rw [first,Fin.snoc_last]
  change _ = ∑ x : Vec k s, if Fin.snoc x b ∈ quadraticScalarMask O then payload (Fin.snoc x b) else 0
  simp_rw [active]
  by_cases nb : b = 0
  · simp [nb]
  · simp only [nb,ne_eq,not_false_eq_true,ite_true,true_and]
    unfold phaseSum
    rw [←e.symm.toEquiv.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    change (∑ a : Vec k m, if geomGrid E.openSet (e.symm (a,x)) then ψ (b*eval (e.symm (a,x)) E.F+dot l (e.symm (a,x))) else 0) = _
    simp only [mask]
    by_cases hx : x ∈ O
    · simp only [hx,ite_true,payload,phaseSum,Set.mem_univ,quadraticScalarConstant,quadraticScalarMatrix,
        quadraticScalarLinear,first,Fin.snoc_last,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [←ψ.map_add_eq_mul,model a x hx,endpoint_dualFrame]
      have scale : quad (b • A x) a = b*quad (A x) a := by
        change a ⬝ᵥ (b • A x).mulVec a = b*(a ⬝ᵥ (A x).mulVec a)
        rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
      have lin : dot (b • D x + normalCovector e l) a = b*dot (D x) a + dot (normalCovector e l) a := by
        change _ ⬝ᵥ a = _
        rw [add_dotProduct,smul_dotProduct]; rfl
      rw [scale,lin]
      congr 1
      ring
    · simp [hx]

end DimensionGrowth
