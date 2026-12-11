/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseBounds
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointFrame
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTraceBounds
import Mathlib.Algebra.MvPolynomial.Funext

/-! The original single-scalar phase is defined over the finite residue
field, even when the free subspace and the normal mask need a splitting
field. Its point sum is the normalized original Fourier transform. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

def singleEndpointOriginalDomain (E : Endpoint k n f t) : Set (Vec (Alg k) (n+1)) :=
  {z | z (Fin.last n) ≠ 0 ∧ front z ∈ E.openSet}

def singleEndpointOriginalPolynomial (E : Endpoint k n f t) (l : Vec k n) : Poly k (n+1) :=
  X (Fin.last n) * rename (Fin.castAdd 1) E.F + rename (Fin.castAdd 1) (linForm l)

def singleEndpointOriginalPhase (E : Endpoint k n f t) (l : Vec k n) : Phase k 0 (n+1) :=
  polynomialPhase (singleEndpointOriginalDomain E) (singleEndpointOriginalPolynomial E l)

theorem singleEndpointOriginalPhase_definedOver (E : Endpoint k n f t) (l : Vec k n) :
    (singleEndpointOriginalPhase E l).definedOver := by
  apply polynomialPhase_definedOver
  intro σ z
  change σ (z (Fin.last n)) ≠ 0 ∧ extendVec σ.toRingHom (front z) ∈ E.openSet ↔ _
  rw [E.descent,map_ne_zero]
  rfl

/-- The cubic degree of the original equation follows from the
geometric normal form, even if the free coordinates do not descend. -/
theorem endpoint_geometricCubicDegree (E : Endpoint k n f t) : (geometric E.F).totalDegree ≤ 3 := by
  let K := Alg k
  let A := (LinearMap.fst K (Vec K f) (Vec K t)).comp E.frame.toLinearMap
  let T := (LinearMap.snd K (Vec K f) (Vec K t)).comp E.frame.toLinearMap
  have form : geometric E.F =
      (∑ i : Fin f, linearPullback A (X i)*linearPullback T (E.H i)) + linearPullback T E.G := by
    apply MvPolynomial.funext
    intro x
    rw [E.eqn]
    simp [dot,eval_linearPullback,A,T]
  rw [form]
  apply (totalDegree_add ..).trans (max_le _ ((linearPullback_totalDegree_le ..).trans E.cubic.totalDegree_le))
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul ..).trans
  exact Nat.add_le_add ((linearPullback_totalDegree_le ..).trans (by simp : (X i : Poly K f).totalDegree ≤ 1))
    ((linearPullback_totalDegree_le ..).trans (E.quad i).totalDegree_le)

theorem singleEndpointOriginalPhase_bounded (n f t b : ℕ) :
    ∃ B, ∀ (k : Type) [Field k] (E : Endpoint k n f t), complexity E.openSet b →
      ∀ l, (singleEndpointOriginalPhase E l).bounded B := by
  let A := n+1+b
  let D := n+1+1+1
  obtain ⟨B,phase⟩ := geometricPolynomialPhase_bounded (n+1) (A+D+A*D) 4
  refine ⟨B,?_⟩
  intro k _ E mask l
  apply phase
  · let J : Vec (Alg k) (n+1) →ₗ[Alg k] Vec (Alg k) n :=
      LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 1)
    let Z : Chart (Alg k) (n+1) := ⟨[],[X (Fin.last n)]⟩
    have cut : Z.bounded 1 := by simp [Z,Chart.bounded]
    have eq : singleEndpointOriginalDomain E = J ⁻¹' E.openSet ∩ Z.carrier := by
      ext z
      simp [J,Z,singleEndpointOriginalDomain,Chart.carrier,and_comm]
      intro _
      rfl
    rw [eq]
    exact (complexity_linearPullback J mask).inter (Chart.complexity_carrier cut)
  · let ι := algebraMap k (Alg k)
    have linear : (geometric (linForm l)).totalDegree ≤ 1 := by
      apply IsHomogeneous.totalDegree_le ((IsHomogeneous.sum _ _ 1 ?_).map ι)
      exact fun i _ ↦ isHomogeneous_C_mul_X (l i) i
    simp only [geometric,singleEndpointOriginalPolynomial,map_add,map_mul,map_X,map_rename]
    apply (totalDegree_add ..).trans (max_le _ ((totalDegree_rename_le ..).trans (linear.trans (by decide))))
    apply (totalDegree_mul ..).trans
    exact Nat.add_le_add (by simp : (X (Fin.last n) : Poly (Alg k) (n+1)).totalDegree ≤ 1)
      ((totalDegree_rename_le ..).trans (endpoint_geometricCubicDegree E))

/-- This identity uses the embedding of the ground field and no
coordinate change on its grid. The scalar sum in the phase has dimension one. -/
theorem singleEndpointOriginalPhase_trace [Fintype k] (E : Endpoint k n f t)
    (ψ : AddChar k ℂ) (l : Vec k n) :
    E.original ψ 0 l false = (Fintype.card k : ℂ)⁻¹ *
      extensionSum (singleEndpointOriginalPhase E l) (Algebra.ofId k (Alg k)) ψ 0 := by
  classical
  let ι := Algebra.ofId k (Alg k)
  let P := singleEndpointOriginalPolynomial E l
  have inv (a : k) : geometricValue ι (ι a) = a := Function.leftInverse_invFun ι.injective a
  have unit : geometricValue ι 1 = 1 := by simpa only [map_one] using inv 1
  have char (a : k) : extendChar (E := k) ψ a = ψ a := by simp [extendChar]
  have val (z : Vec k (n+1)) : geometricValue ι (eval (extendVec ι.toRingHom z) (geometric P)) = eval z P :=
    (congrArg (geometricValue ι) (MvPolynomial.map_eval ι.toRingHom z P).symm).trans (inv _)
  have head (x : Vec k n) (a : k) : front (Fin.snoc x a) = x := by
    funext i
    change (Fin.snoc (α := fun _ : Fin (n+1) ↦ k) x a) i.castSucc = x i
    simp
  have expr (x : Vec k n) (a : k) : eval (Fin.snoc x a) P = a*eval x E.F+dot l x := by
    simp only [P,singleEndpointOriginalPolynomial,map_add,map_mul,eval_X,Fin.snoc_last,eval_rename]
    have eq : (Fin.snoc x a) ∘ Fin.castAdd 1 = x := head x a
    simp [eq,linForm,dot]
  have openAt (x : Vec k n) (a : k) : extendVec ι.toRingHom (Fin.snoc x a) ∈ singleEndpointOriginalDomain E ↔
      a ≠ 0 ∧ geomGrid E.openSet x := by
    change ι ((Fin.snoc x a : Vec k (n+1)) (Fin.last n)) ≠ 0 ∧
      extendVec ι.toRingHom (front (Fin.snoc x a)) ∈ _ ↔ _
    rw [Fin.snoc_last,map_ne_zero,head]; rfl
  rw [singleEndpoint_original_normalization]
  congr 1
  change _ = ∑ z : Vec k (n+1), if extendVec ι.toRingHom z ∈ singleEndpointOriginalDomain E
    then (quadraticChar k (geometricValue ι 1) : ℂ) *
      extendChar (E := k) ψ (geometricValue ι (eval (extendVec ι.toRingHom z) (geometric P))) else 0
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) ↦ k)).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  change (if a ≠ 0 then _ else 0) = ∑ x : Vec k n,
    if extendVec ι.toRingHom (Fin.snoc x a) ∈ singleEndpointOriginalDomain E then
      (quadraticChar k (geometricValue ι 1) : ℂ) *
        extendChar (E := k) ψ (geometricValue ι (eval (extendVec ι.toRingHom (Fin.snoc x a)) (geometric P)))
    else 0
  simp only [openAt,unit,map_one,Int.cast_one,one_mul,val,char,expr]
  by_cases ha : a = 0 <;> simp [ha,phaseSum]

/-- The original normalization subtracts one from the Weil exponent.
No Frobenius action on a reduced geometric phase is used here. -/
theorem singleEndpointOriginalPhase_rankBounds (H : EtaleData) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (n f t b : ℕ) :
    ∃ C p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (E : Endpoint k n f t) (ψ : AddChar k ℂ) (l : Vec k n), ψ ≠ 1 → complexity E.openSet b →
        (∀ u : ℕ, (∀ i > 2*f+u, H.rank (singleEndpointOriginalPhase E l) ψ 0 i = 0) →
          ‖E.original ψ 0 l false‖ ≤ C * residueSize k^((f:ℝ)-1+(u:ℝ)/2)) ∧
        ((∀ i, H.rank (singleEndpointOriginalPhase E l) ψ 0 i = 0) → E.original ψ 0 l false = 0) := by
  obtain ⟨B,size⟩ := singleEndpointOriginalPhase_bounded n f t b
  obtain ⟨C,p₀,bound⟩ := extensionSum_of_geometricRank H trace betti B
  refine ⟨C,max 2 p₀,?_⟩
  intro k _ _ good E ψ l nontriv mask
  let ι := Algebra.ofId k (Alg k)
  let P := singleEndpointOriginalPhase E l
  have res := bound k 0 (n+1) P ψ (lt_of_le_of_lt (le_max_right ..) good)
    (by omega) (singleEndpointOriginalPhase_definedOver E l) (size k E mask l) nontriv k ι 0
  have par : extendVec ι.toRingHom (0 : Vec k 0) = 0 := Subsingleton.elim .. 
  dsimp only at res
  rw [par] at res
  have pos : 0 < residueSize k := by unfold residueSize; positivity
  rw [singleEndpointOriginalPhase_trace]
  constructor
  · intro u cutoff
    have nr : ‖(Fintype.card k : ℂ)⁻¹‖ = (residueSize k)⁻¹ := by simp [residueSize]
    rw [norm_mul,nr]
    calc
      _ ≤ (residueSize k)⁻¹ * (C * residueSize k^(((2*f+u : ℕ):ℝ)/2)) :=
        mul_le_mul_of_nonneg_left (res.1 (2*f+u) cutoff) (inv_nonneg.mpr pos.le)
      _ = C * (residueSize k^(-1:ℝ) * residueSize k^(((2*f+u : ℕ):ℝ)/2)) := by
        rw [Real.rpow_neg_one]; ring
      _ = _ := by
        rw [←Real.rpow_add pos]
        push_cast
        congr 2
        ring
  · intro zero
    rw [show extensionSum P ι ψ 0 = 0 from res.2 zero,mul_zero]

end DimensionGrowth
