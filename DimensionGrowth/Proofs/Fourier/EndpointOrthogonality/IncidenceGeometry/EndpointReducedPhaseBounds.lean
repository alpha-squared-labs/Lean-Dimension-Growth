/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointScalarNormalForm
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! Uniform complexity of the very reduced phase appearing in `Claim.nonsplitOrthogonality`.
Differences along the free coordinate axes give its incidence equations;
the phase itself is the original polynomial restricted to the zero section. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.Endpoint

variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)

def scalarZeroSection : Vec (Alg k) (t+2) →ₗ[Alg k] Vec (Alg k) (2+n) where
  toFun := E.scalarLift 0
  map_add' z w := by
    have both : ((0 : Vec (Alg k) f),front (z+w)) = (0,front z) + (0,front w) := by
      ext <;> simp [front]
    funext j
    cases j using Fin.addCases with
    | left i => simp [scalarLift,back]
    | right i =>
      simpa only [scalarLift,Fin.append_right,Pi.add_apply] using congrFun
        ((congrArg E.frame.symm both).trans (map_add E.frame.symm _ _)) i
  map_smul' c z := by
    have both : ((0 : Vec (Alg k) f),front (c • z)) = c • (0,front z) := by ext <;> simp [front]
    funext j
    cases j using Fin.addCases with
    | left i => simp [scalarLift,back]
    | right i =>
      simpa only [scalarLift,Fin.append_right,Pi.smul_apply,RingHom.id_apply] using congrFun
        ((congrArg E.frame.symm both).trans (map_smul E.frame.symm _ _)) i

def scalarSlicePolynomial (h l : Vec k n) (a : Vec (Alg k) f) : Poly (Alg k) (t+2) :=
  linearPullback E.scalarZeroSection (affineTranslate (Fin.append (0 : Vec (Alg k) 2) (E.frame.symm (a,0)))
    (geometric (E.originalScalarPolynomial h l)))

theorem scalarSlicePolynomial_eval (h l : Vec k n) (a : Vec (Alg k) f) (z : Vec (Alg k) (t+2)) :
    eval z (E.scalarSlicePolynomial h l a) =
      (E.originalScalarPhase h l true).value 0 (E.scalarLift a z) := by
  rw [scalarSlicePolynomial,eval_linearPullback,affineTranslate_eval]
  apply congrArg (fun u ↦ eval u (geometric (E.originalScalarPolynomial h l)))
  have frame : E.frame.symm ((0 : Vec (Alg k) f),front z) + E.frame.symm (a,0) =
      E.frame.symm (a,front z) := by rw [←map_add]; simp
  funext j
  cases j using Fin.addCases with
  | left i => simp [scalarZeroSection,scalarLift]
  | right i => simpa [scalarZeroSection,scalarLift] using congrFun frame i

/-- Both incidence equations and residual phase have degree at most four,
including after arbitrary geometric changes of frame. -/
theorem scalarSlicePolynomial_degree (h l : Vec k n) (a : Vec (Alg k) f) :
    (E.scalarSlicePolynomial h l a).totalDegree ≤ 4 := by
  apply (linearPullback_totalDegree_le ..).trans
  rw [affineTranslate_degree]
  exact E.originalScalarPolynomial_degree h l

theorem reduced_eq_scalarPolynomial (h l : Vec k n) (pair : Bool) :
    E.reduced h l pair = geometricPolynomialPhase ((E.reduced h l pair).domain 0) (E.scalarSlicePolynomial h l 0) := by
  apply congrArg (fun v : Vec (Alg k) 0 → Vec (Alg k) (t+2) → Alg k ↦
    (⟨fun _ ↦ (E.reduced h l pair).domain 0,v,fun _ _ ↦ 1⟩ : Phase k 0 (t+2)))
  funext _ z
  change (E.reduced h l pair).value 0 z = eval z (E.scalarSlicePolynomial h l 0)
  simpa only [dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] using ((E.scalarSlicePolynomial_eval h l 0 z).trans (E.scalarLift_value h l pair 0 z)).symm

theorem reduced_bounded (n f t b : ℕ) : ∃ B, ∀ (k : Type) [Field k]
    (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool), complexity E.openSet b →
    (E.reduced h l pair).bounded B := by
  obtain ⟨A,bounded⟩ := originalScalarPhase_bounded n b
  let m := (t+2)+A
  let d := (t+2)+(f+4)+1
  obtain ⟨B,phase⟩ := geometricPolynomialPhase_bounded (t+2) (m+d+m*d) 4
  refine ⟨B,?_⟩
  intro k _ E h l pair mask
  let K := Alg k
  let original := E.originalScalarPhase h l pair
  let reduced := E.reduced h l pair
  let P := E.scalarSlicePolynomial h l
  let eqn (i : Fin f) := P (Pi.single i 1) - P 0
  let Z : Chart K (t+2) := ⟨List.ofFn eqn,[]⟩
  have value (a : Vec K f) (z) :
      eval z (P a) = dot a (E.freeCoefficient h l z) + reduced.value 0 z := by
    exact (E.scalarSlicePolynomial_eval ..).trans (E.scalarLift_value h l true a z)
  have zero (z : Vec K (t+2)) : eval z (P 0) = reduced.value 0 z := by
    simpa [dot] using value 0 z
  have locus (z : Vec K (t+2)) : z ∈ Z.carrier ↔ E.freeCoefficient h l z = 0 := by
    simp only [Z,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_ofFn_iff,
      List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,eqn,map_sub,sub_eq_zero]
    rw [funext_iff]
    apply forall_congr' fun i ↦ ?_
    rw [value,zero]
    change (Pi.single i 1 ⬝ᵥ _ + _ = _) ↔ _
    rw [single_one_dotProduct,add_eq_right]
    rfl
  have chart : Z.bounded (f+4) := by
    refine ⟨by simp [Z],?_⟩
    intro Q hQ
    obtain ⟨i,rfl⟩ : ∃ i,eqn i = Q := by simpa [Z] using hQ
    exact (totalDegree_sub ..).trans (max_le ((E.scalarSlicePolynomial_degree ..).trans (by omega))
      ((E.scalarSlicePolynomial_degree ..).trans (by omega)))
  have source : complexity (original.domain 0) A := by
    have cx := (bounded k f t E h l pair mask).1.fibre (0 : Vec K 0)
    convert cx using 1
    ext z
    change z ∈ original.domain 0 ↔ (fun j ↦ Fin.append (0 : Vec K 0) z (j.natAdd 0)) ∈ original.domain 0
    simp only [Fin.append_right]
  have incidence : reduced.domain 0 = (E.scalarZeroSection ⁻¹' original.domain 0) ∩ Z.carrier := by
    ext z
    change _ ↔ _ ∧ z ∈ Z.carrier
    rw [locus]
    exact E.reduced_domain_coefficient h l pair z
  have domain : complexity (reduced.domain 0) (m+d+m*d) := by
    rw [incidence]
    exact (complexity_linearPullback E.scalarZeroSection source).inter (Chart.complexity_carrier chart)
  exact (congrArg (fun S : Phase k 0 (t+2) ↦ S.bounded B) (E.reduced_eq_scalarPolynomial h l pair)).mpr
    (phase k _ (P 0) domain (E.scalarSlicePolynomial_degree ..))

end DimensionGrowth.Endpoint
