/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointOriginalPhase

/-! The geometric incidence phase and the two cohomological facts needed
to pass from it to the original Fourier transform. Neither geometric
input refers to a Fourier estimate or a Frobenius trace on the incidence. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

def singleEndpointGeometricPhase (E : Endpoint k n f t) (l : Vec k n) : Phase k 0 (t+1) :=
  let freq := extendVec (algebraMap k (Alg k)) l
  let v := normalCovector E.frame freq
  let w := tangentCovector E.frame freq
  geometricPolynomialPhase (singleEndpointIncidence E v)
    (X (Fin.last t)*rename (Fin.castAdd 1) E.G + rename (Fin.castAdd 1) (linForm w))

/-- In geometric free coordinates, the original phase is exactly linear
in a, its remainder is the incidence phase, and the incidence cuts out
the zero coefficient on the original scalar and mask domain. -/
theorem singleEndpointGeometricPhase_normalForm (E : Endpoint k n f t) (l : Vec k n)
    (a : Vec (Alg k) f) (x : Vec (Alg k) t) (b : Alg k) :
    let freq := extendVec (algebraMap k (Alg k)) l
    let v := normalCovector E.frame freq
    let coeff := b • (fun i ↦ eval x (E.H i))+v
    let y := Fin.snoc (E.frame.symm (a,x)) b
    let z := Fin.snoc x b
    (y ∈ (singleEndpointOriginalPhase E l).domain 0 ↔ b ≠ 0 ∧ x ∈ E.normalOpen) ∧
    (singleEndpointOriginalPhase E l).value 0 y =
      dot a coeff + (singleEndpointGeometricPhase E l).value 0 z ∧
    (z ∈ (singleEndpointGeometricPhase E l).domain 0 ↔ b ≠ 0 ∧ x ∈ E.normalOpen ∧ coeff = 0) := by
  classical
  intro freq v coeff y z
  let w := tangentCovector E.frame freq
  let h := fun i ↦ eval x (E.H i)
  have head {m : ℕ} (u : Vec (Alg k) m) : front (Fin.snoc u b) = u := by
    funext i
    change (Fin.snoc (α := fun _ : Fin (m+1) ↦ Alg k) u b) i.castSucc = u i
    simp
  have renameHead {m : ℕ} (u : Vec (Alg k) m) : (Fin.snoc u b) ∘ Fin.castAdd 1 = u := head u
  have entry {m : ℕ} (u : Vec (Alg k) m) (i : Fin m) :
      (Fin.snoc u b : Vec (Alg k) (m+1)) (i.castAdd 1) = u i := congrFun (head u) i
  have orig (u : Vec (Alg k) n) : (singleEndpointOriginalPhase E l).value 0 (Fin.snoc u b) =
      b*eval u (geometric E.F)+dot freq u := by
    change eval _ (geometric (singleEndpointOriginalPolynomial E l)) = _
    simp [geometric,singleEndpointOriginalPolynomial,map_rename,eval_rename,renameHead,linForm,dot,freq,extendVec,entry]
  have reduced : (singleEndpointGeometricPhase E l).value 0 z = b*eval x E.G+dot w x := by
    change eval (Fin.snoc x b) (X _ * rename _ E.G + rename _ (linForm w)) = _
    simp [eval_rename,renameHead,linForm,dot,entry]
  refine ⟨?_,?_,?_⟩
  · change (y (Fin.last n) ≠ 0 ∧ front y ∈ E.openSet) ↔ _
    simp only [y,Fin.snoc_last,head,E.open_eq,E.frame.apply_symm_apply]
  · have coef : dot a coeff = b*dot a h+dot v a := by
      change a ⬝ᵥ (b • h+v) = b*(a ⬝ᵥ h)+v ⬝ᵥ a
      rw [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm a v]
    rw [show y = Fin.snoc (E.frame.symm (a,x)) b from rfl,orig,E.eqn,E.frame.apply_symm_apply,
      endpoint_dualFrame,reduced,coef]
    change b*(dot a h+eval x E.G)+(dot v a+dot w x) = _
    ring
  · change (z (Fin.last t) ≠ 0 ∧ front z ∈ E.normalOpen ∧ ∀ i,
      z (Fin.last t)*eval (front z) (E.H i) = -v i) ↔ _
    simp only [z,Fin.snoc_last,head,coeff,funext_iff,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,add_eq_zero_iff_eq_neg]

theorem singleEndpointGeometricPhase_bounded (n f t b : ℕ) :
    ∃ B, ∀ (k : Type) [Field k] (E : Endpoint k n f t), complexity E.openSet b →
      ∀ l, (singleEndpointGeometricPhase E l).bounded B := by
  obtain ⟨A,incidence⟩ := singleEndpointIncidence_complexity n f t b
  obtain ⟨B,phase⟩ := geometricPolynomialPhase_bounded (t+1) A 4
  refine ⟨B,?_⟩
  intro k _ E mask l
  apply phase
  · exact incidence k E mask _
  · let w := tangentCovector E.frame (extendVec (algebraMap k (Alg k)) l)
    have linear : (linForm w).IsHomogeneous 1 := IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_C_mul_X (w i) i
    apply (totalDegree_add ..).trans (max_le _ ((totalDegree_rename_le ..).trans (linear.totalDegree_le.trans (by decide))))
    apply (totalDegree_mul ..).trans
    exact Nat.add_le_add (by simp : (X (Fin.last t) : Poly (Alg k) (t+1)).totalDegree ≤ 1)
      ((totalDegree_rename_le ..).trans E.cubic.totalDegree_le)

/-- Geometric cohomological dimension and the zero complex of the empty
space, specialized to the compact cohomology of a bounded phase. The
phase only needs to be defined over the algebraic closure for this fact. -/
def geometricPhaseCohomologicalDimension (H : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (m : ℕ) (A : Phase k 0 m) (ψ : AddChar k ℂ),
    ringChar k ≠ 2 → ψ ≠ 1 → (∃ B, A.bounded B) →
    (∀ d : ℕ, dimAtMost (A.domain 0) d → ∀ i > 2*d, H.rank A ψ 0 i = 0) ∧
    (A.domain 0 = ∅ → ∀ i, H.rank A ψ 0 i = 0)

/-- At the level of geometric ranks, integration in the geometric free
variables gives extension by zero from the incidence, with shift 2f.
The Tate twist is invisible to ranks. No choice of a rational frame or
Frobenius-equivariant descent of the reduced phase enters this statement. -/
def singleEndpointGeometricRankShift (H : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (n f t : ℕ) (E : Endpoint k n f t)
    (l : Vec k n) (ψ : AddChar k ℂ), ringChar k ≠ 2 → ψ ≠ 1 →
    (∃ b, complexity E.openSet b) → ∀ i, H.rank (singleEndpointOriginalPhase E l) ψ 0 i =
      if 2*f ≤ i then H.rank (singleEndpointGeometricPhase E l) ψ 0 (i-2*f) else 0

/-- The degree shift, geometric cohomological dimension, trace formula
and Betti bound are sufficient for the entire four-normal single endpoint
claim, including exact vanishing outside a uniformly constructible support. -/
theorem fourNormalSingle_of_geometricPushforward (H : EtaleData) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (dimension : geometricPhaseCohomologicalDimension H)
    (shift : singleEndpointGeometricRankShift H) : Claim.fourNormalSingle := by
  intro f b
  obtain ⟨C,p₀,original⟩ := singleEndpointOriginalPhase_rankBounds H trace betti (f+4) f 4 b
  obtain ⟨D,support⟩ := singleEndpoint_supportGeometry f 4
  obtain ⟨B,bounded⟩ := singleEndpointGeometricPhase_bounded (f+4) f 4 b
  refine ⟨C,max p₀ 2,D,?_⟩
  intro k _ _ good E ψ nontriv mask fibre
  obtain ⟨S,complexityS,codim,nonempty⟩ := support k E
  refine ⟨S,complexityS,codim,?_⟩
  intro l
  let freq := extendVec (algebraMap k (Alg k)) l
  let v := normalCovector E.frame freq
  let P := singleEndpointGeometricPhase E l
  have odd : ringChar k ≠ 2 := by omega
  have ranks := dimension k (4+1) P ψ odd nontriv ⟨B,bounded k E mask l⟩
  have moved := shift k (f+4) f 4 E l ψ odd nontriv ⟨b,mask⟩
  have bounds := original k (lt_of_le_of_lt (le_max_left ..) good) E ψ l nontriv mask
  constructor
  · have high := ranks.1 2 (fibre v)
    have cutoff (i : ℕ) (hi : 2*f+4 < i) : H.rank (singleEndpointOriginalPhase E l) ψ 0 i = 0 := by
      rw [moved i,ite_eq_left (by omega)]
      exact high _ (by omega)
    have exp : (f:ℝ)-1+((4:ℕ):ℝ)/2 = ((f+1:ℕ):ℝ) := by push_cast; ring
    simpa only [exp,Real.rpow_natCast] using bounds.1 4 cutoff
  · intro outside
    have noPoints : singleEndpointIncidence E v = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (fun hx ↦ outside (nonempty freq hx))
    have zero := ranks.2 noPoints
    apply bounds.2
    intro i
    rw [moved i]
    split_ifs
    · exact zero _
    · rfl

end DimensionGrowth
