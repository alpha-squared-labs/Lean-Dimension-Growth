/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.FiniteModels
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection

/-! The single-endpoint support and the uniformly constructible fibre of
the original mask. All equations for the mask may be geometric. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

def normalCovector (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) (l : Vec k n) : Vec k f :=
  fun i ↦ dot l (e.symm (Pi.single i 1,0))

def tangentCovector (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) (l : Vec k n) : Vec k t :=
  fun j ↦ dot l (e.symm (0,Pi.single j 1))

private theorem dualInCoordinates {s : ℕ} (F : Module.Dual k (Vec k s)) (x : Vec k s) :
    F x = dot (fun i ↦ F (Pi.single i 1)) x := by
  classical
  have axis (i : Fin s) : (fun j : Fin s ↦ if i = j then (1:k) else 0) = Pi.single i 1 := by
    funext j; simp [Pi.single_apply,eq_comm]
  rw [LinearMap.pi_apply_eq_sum_univ F]
  simp only [axis,smul_eq_mul,dot,mul_comm]

theorem endpoint_dualFrame (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) (l : Vec k n)
    (a : Vec k f) (x : Vec k t) :
    dot l (e.symm (a,x)) = dot (normalCovector e l) a + dot (tangentCovector e l) x := by
  let L := (dotProductEquiv k (Fin n) l).comp e.symm.toLinearMap
  let A := L.comp (LinearMap.inl k (Vec k f) (Vec k t))
  let T := L.comp (LinearMap.inr k (Vec k f) (Vec k t))
  change L (a,x) = _
  have dec : (a,x) = (a,0)+(0,x) := by simp
  rw [dec,map_add]
  exact congrArg₂ (·+·) (dualInCoordinates A a) (dualInCoordinates T x)

/-- The scalar multiplied by the simultaneous quadratic output equals the
negative normal frequency. This is measured on the geometric mask
in the designated normal coordinates and the one scalar. -/
def singleEndpointIncidence (E : Endpoint k n f t) (v : Vec (Alg k) f) : Set (Vec (Alg k) (t+1)) :=
  {z | z (Fin.last t) ≠ 0 ∧ front z ∈ E.normalOpen ∧ ∀ i, z (Fin.last t)*eval (front z) (E.H i) = -v i}

theorem complexity_linearPullback {K : Type} [Field K] {m N b : ℕ}
    (L : Vec K m →ₗ[K] Vec K N) {S : Set (Vec K N)} (hS : complexity S b) :
    complexity (L ⁻¹' S) (m+b) := by
  obtain ⟨_,parts,len,bounds,rfl⟩ := hS
  let pull (U : Chart K N) : Chart K m := ⟨U.equations.map (linearPullback L),U.inequations.map (linearPullback L)⟩
  refine ⟨Nat.le_add_right ..,parts.map pull,(List.length_map ..).le.trans (len.trans (Nat.le_add_left ..)),?_,?_⟩
  · intro V hv
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp hv
    refine ⟨by simpa [pull] using (bounds U hu).1.trans (Nat.le_add_left ..),?_⟩
    intro g hg
    obtain ⟨F,hF,rfl⟩ : ∃ F ∈ U.equations++U.inequations,linearPullback L F = g := by
      simpa only [pull,←List.map_append,List.mem_map] using hg
    exact (linearPullback_totalDegree_le L F).trans (((bounds U hu).2 F hF).trans (Nat.le_add_left ..))
  · ext x
    simp [pull,Chart.carrier,eval_linearPullback]

/-- A bound on the entire original open set gives a uniform complexity
bound for every single-endpoint incidence, without a rational chart for
the normal mask. -/
theorem singleEndpointIncidence_complexity (n f t b : ℕ) : ∃ A, ∀ (k : Type) [Field k]
    (E : Endpoint k n f t), complexity E.openSet b → ∀ v, complexity (singleEndpointIncidence E v) A := by
  let m := t+1
  let D := m+(f+4)+1
  refine ⟨(m+b)+D+(m+b)*D,?_⟩
  intro k _ E mask v
  let tailMap : Vec (Alg k) (t+1) →ₗ[Alg k] Vec (Alg k) t :=
    LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 1)
  let L := E.frame.symm.toLinearMap.comp ((LinearMap.inr (Alg k) (Vec (Alg k) f) (Vec (Alg k) t)).comp tailMap)
  let G (i : Fin f) : Poly (Alg k) (t+1) := X (Fin.last t)*rename (Fin.castAdd 1) (E.H i)+C (v i)
  let Z : Chart (Alg k) (t+1) := ⟨List.ofFn G,[X (Fin.last t)]⟩
  have bd : Z.bounded (f+4) := by
    refine ⟨by simp [Z],?_⟩
    intro F hF
    rcases List.mem_append.mp hF with he | he
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      apply (totalDegree_add ..).trans (max_le _ _)
      · apply (totalDegree_mul ..).trans
        have le := (totalDegree_rename_le (Fin.castAdd 1) (E.H i)).trans (E.quad i).totalDegree_le
        simp only [totalDegree_X]
        omega
      · simp
    · obtain rfl := List.mem_singleton.mp he
      simp
  have cz : complexity Z.carrier D := Chart.complexity_carrier bd
  have eq : singleEndpointIncidence E v = L ⁻¹' E.openSet ∩ Z.carrier := by
    ext z
    have openData : L z ∈ E.openSet ↔ front z ∈ E.normalOpen := by
      rw [E.open_eq]
      change (E.frame (E.frame.symm (0,front z))).2 ∈ _ ↔ _
      rw [E.frame.apply_symm_apply]
    simp only [singleEndpointIncidence,Set.mem_inter_iff,Set.mem_preimage,openData,Z,Chart.carrier,
      Set.mem_ofPred_eq,List.forall_mem_ofFn_iff,G,map_add,map_mul,eval_X,eval_C,eval_rename,List.mem_singleton,forall_eq,
      add_eq_zero_iff_eq_neg,Function.comp_def]
    change (_ ∧ _ ∧ _) ↔ _ ∧ _ ∧ _
    tauto
  rw [eq]
  exact (complexity_linearPullback L mask).inter cz

/-- In original dual coordinates the image of the homogeneous normal
quadrics has t parameters; the tangent covector has t free parameters.
Thus already the unmasked support has codimension at least f-t. -/
theorem singleEndpoint_supportGeometry (f t : ℕ) : ∃ A, ∀ (k : Type) [Field k]
    (E : Endpoint k (f+t) f t), ∃ S : Set (Vec (Alg k) (f+t)), complexity S A ∧ codimAtLeast S (f-t) ∧
      ∀ l, (singleEndpointIncidence E (normalCovector E.frame l)).Nonempty → l ∈ S := by
  classical
  obtain ⟨A,images⟩ := parametrizedImage_complexity t t (f+t) (t+1) 2
  refine ⟨A,?_⟩
  intro k _ E
  let K := Alg k
  let axis (j : Fin (f+t)) := E.frame (Pi.single j 1)
  let G (j : Fin (f+t)) : Poly K (t+t) :=
    (∑ i, rename (Fin.castAdd t) (E.H i)*C ((axis j).1 i)) +
    ∑ i, X (i.natAdd t)*C ((axis j).2 i)
  let S := parametrizedImage (Set.univ : Set (Vec K t)) G
  let chart : Chart K t := ⟨[],[]⟩
  have all : complexity (Set.univ : Set (Vec K t)) (t+1) :=
    ⟨by omega,[chart],by simp,by simp [chart,Chart.bounded],by simp [chart,Chart.carrier]⟩
  have deg (j) : (G j).totalDegree ≤ 2 := (totalDegree_add ..).trans (max_le
    (totalDegree_finsetSum_le (fun i _ ↦ (totalDegree_mul ..).trans (by
      simp only [totalDegree_C,Nat.add_zero]; exact (totalDegree_rename_le ..).trans (E.quad i).totalDegree_le)))
    (totalDegree_finsetSum_le (fun i _ ↦ (totalDegree_mul ..).trans (by simp))))
  refine ⟨S,images K _ G all deg,Or.inr ⟨by omega,?_⟩,?_⟩
  · by_cases h : t ≤ f
    · rw [show f+t-(f-t) = t+t by omega,Nat.cast_add]
      exact (parametrizedImage_dimension _ G).trans_eq (by rw [affineDim_univ])
    · rw [show f+t-(f-t) = f+t by omega]
      exact (affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ (f+t))
  · rintro l ⟨z,_,_,eq⟩
    let x := front z
    let b := z (Fin.last t)
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-b) (by decide : 0 < 2)
    have val (i) : eval (s • x) (E.H i) = normalCovector E.frame l i := by
      rw [(E.quad i).eval_smul,hs,neg_mul,neg_eq_iff_eq_neg]
      exact eq i
    refine ⟨s • x,Set.mem_univ _,tangentCovector E.frame l,?_⟩
    funext j
    have dual := endpoint_dualFrame E.frame l (axis j).1 (axis j).2
    have inv : E.frame.symm ((axis j).1,(axis j).2) = Pi.single j 1 := E.frame.symm_apply_apply _
    rw [inv] at dual
    simp only [G,map_add,map_sum,map_mul,eval_C,eval_rename,eval_X,Fin.append_right]
    have head : (Fin.append (s • x) (tangentCovector E.frame l)) ∘ Fin.castAdd t = s • x := funext fun i ↦ Fin.append_left .. 
    rw [head]
    simp only [val]
    exact dual.symm.trans (dotProduct_single_one l j)

end DimensionGrowth
