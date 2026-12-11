/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointDiagonalReduction
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometricPushforward
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! The reduced single phase retains an unused scalar coordinate constrained
to zero. Its geometric cohomological dimension can be applied directly
in `Claim.nonsplitOrthogonality`, with no comparison of ranks between distinct phases. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

theorem singleEndpoint_reduced_mem (E : Endpoint k n f t) (l : Vec k n) (z : Vec (Alg k) (t+2)) :
    z∈(E.reduced 0 l false).domain 0 ↔ front (m:=t+1) (n:=1) z∈singleEndpointIncidence E
      (normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)) ∧ back z (1:Fin 2)=0 := by
  let b := back z (0:Fin 2)
  let r := back z (1:Fin 2)
  let x : Vec (Alg k) t := front z
  let h := endpointOutputValue E x
  let v := normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)
  let L (a : Vec (Alg k) f) := dot (extendVec (algebraMap k (Alg k)) l) (E.frame.symm (a,0))
  have cov (a) : L a=v ⬝ᵥ a := by
    rw [show L a=dot (extendVec (algebraMap k (Alg k)) l) (E.frame.symm (a,0)) from rfl,endpoint_dualFrame]
    change v ⬝ᵥ a + _ ⬝ᵥ 0=v ⬝ᵥ a
    rw [dotProduct_zero,add_zero]
  have orth : (∀ a,dot a (b • h)+L a=0) ↔ ∀ i,b*h i= -v i := by
    have eval (a) : dot a (b • h)+L a= a ⬝ᵥ (b • h+v) := by rw [cov,dotProduct_comm v,dotProduct_add];rfl
    simp_rw [eval]
    constructor
    · intro all i
      have eq := (single_one_dotProduct i (b • h+v)).symm.trans (all (Pi.single i 1))
      exact add_eq_zero_iff_eq_neg.mp eq
    · intro each a
      have zero : b • h+v=0 := funext fun i ↦ add_eq_zero_iff_eq_neg.mpr (each i)
      rw [zero,dotProduct_zero]
  change ((b≠0 ∧ r=0) ∧ x∈E.normalOpen ∧ (false=true → _) ∧
    (∀ a,dot a (b • h + r • _) + L a=0)) ↔ (b≠0 ∧ x∈E.normalOpen ∧ ∀ i,b*h i= -v i) ∧ r=0
  by_cases zero : r=0 <;> simp [zero,orth]

private def appendScalarZero (K : Type) [Field K] (t : ℕ) : Vec K (t+1) →ₗ[K] Vec K (t+2) where
  toFun z := Fin.snoc z 0
  map_add' a b := funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
  map_smul' s a := funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i

theorem singleEndpoint_reduced_dimension (E : Endpoint k n f t) (l : Vec k n) (d : ℕ)
    (bound : dimAtMost (singleEndpointIncidence E (normalCovector E.frame (extendVec (algebraMap k (Alg k)) l))) d) :
    dimAtMost ((E.reduced 0 l false).domain 0) d := by
  let I := singleEndpointIncidence E (normalCovector E.frame (extendVec (algebraMap k (Alg k)) l))
  let J := appendScalarZero (Alg k) t
  let L : Vec (Alg k) (t+2) →ₗ[Alg k] Vec (Alg k) (t+1) := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 1)
  apply dimAtMost_of_affineDim_le _
  apply (linearImage_dimension_le I _ L J (fun z hz ↦ ((singleEndpoint_reduced_mem E l z).mp hz).1) ?_).trans (affineDim_le_of_dimAtMost bound)
  intro z hz
  have last := ((singleEndpoint_reduced_mem E l z).mp hz).2
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change (Fin.snoc (α:=fun _ ↦ Alg k) (front (m:=t+1) (n:=1) z) 0) (Fin.last (t+1))=_
    rw [Fin.snoc_last];exact last.symm
  · change (Fin.snoc (α:=fun _ ↦ Alg k) (front (m:=t+1) (n:=1) z) 0) j.castSucc=_
    rw [Fin.snoc_castSucc];rfl

theorem singleEndpoint_reduced_bounded (n f t b : ℕ) : ∃ B,∀ (k : Type) [Field k] (E : Endpoint k n f t),
    complexity E.openSet b → ∀ l,(E.reduced 0 l false).bounded B := by
  obtain ⟨A,size⟩ := singleEndpointIncidence_complexity n f t b
  let m := t+2
  let d := m+(m+1)+1
  let c := m+A+d+(m+A)*d
  obtain ⟨B,phase⟩ := geometricPolynomialPhase_bounded m c 4
  refine ⟨B,?_⟩
  intro k _ E mask l
  let K := Alg k
  let L : Vec K m →ₗ[K] Vec K (t+1) := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 1)
  let J : Vec K m →ₗ[K] K := LinearMap.proj (Fin.last (t+1))
  let freq := extendVec (algebraMap k (Alg k)) l
  let I := singleEndpointIncidence E (normalCovector E.frame freq)
  let S := (E.reduced 0 l false).domain 0
  let w := tangentCovector E.frame freq
  have dom : S=L ⁻¹' I ∩ (J.ker : Set _) := Set.ext fun x ↦ singleEndpoint_reduced_mem E l x
  have bounded : complexity S c := dom ▸ (complexity_linearPullback L (size k E mask _)).inter (quadricZeroCentre_linearSpace_complexity J.ker)
  let P : Poly K m := (X ((0:Fin 2).natAdd t)+X ((1:Fin 2).natAdd t))*rename (Fin.castAdd 2) E.G+
    rename (Fin.castAdd 2) (linForm w)
  have eq : E.reduced 0 l false=geometricPolynomialPhase S P := by
    apply congrArg (fun g : Vec K 0 → Vec K m → K ↦ (⟨fun _ ↦ S,g,fun _ _ ↦ 1⟩ : Phase k 0 m))
    funext par z
    change back z (0:Fin 2)*eval (front z) E.G+back z (1:Fin 2)*eval (front z+(E.frame _).2) E.G+
      back z (1:Fin 2)*dot (E.frame _).1 _+dot freq (E.frame.symm (0,front z))=eval z P
    have ex : extendVec (n:=n) (algebraMap k (Alg k)) 0=0 := funext fun i ↦ (algebraMap k (Alg k)).map_zero
    rw [ex,map_zero,endpoint_dualFrame]
    simp only [Prod.fst_zero,Prod.snd_zero,add_zero,show ∀ x : Vec K f,dot (0:Vec K f) x=0 from fun _ ↦ zero_dotProduct _,
      show ∀ x : Vec K f,dot x (0:Vec K f)=0 from fun _ ↦ dotProduct_zero _,mul_zero,zero_add]
    simp [P,eval_rename,linForm,dot,front,back,w,Function.comp_def,add_mul];rfl
  rw [eq]
  apply phase k S P bounded
  have linear : (linForm w).IsHomogeneous 1 := IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_C_mul_X (w i) i
  exact (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add
    ((totalDegree_add ..).trans (by simp : max (X ((0:Fin 2).natAdd t) : Poly K m).totalDegree
      (X ((1:Fin 2).natAdd t) : Poly K m).totalDegree≤1)) ((totalDegree_rename_le ..).trans E.cubic.totalDegree_le)))
    ((totalDegree_rename_le ..).trans (linear.totalDegree_le.trans (by decide))))

end DimensionGrowth
