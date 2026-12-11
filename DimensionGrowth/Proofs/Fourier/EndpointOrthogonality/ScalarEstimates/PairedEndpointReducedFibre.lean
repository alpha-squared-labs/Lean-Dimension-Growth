/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.PairedEndpointQuadraticSlices
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointSmallBase

/-! The actual geometric reduced phase of a nonopposite endpoint pair.
Its domain is the coefficient-zero incidence restricted by both original
opens, and its complexity is uniform in the displacement and frequency. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

def pairedEndpointCoefficient (E : Endpoint k n f t) (b r : Alg k) (h l : Vec (Alg k) n)
    (x : Vec (Alg k) t) : Vec (Alg k) f :=
  b • (fun i ↦ eval x (E.H i))+r • (fun i ↦ eval (x+(E.frame h).2) (E.H i))+normalCovector E.frame l

theorem pairedEndpoint_reduced_mem (E : Endpoint k n f t) (h l : Vec k n) (z : Vec (Alg k) (t+2)) :
    z∈(E.reduced h l true).domain 0 ↔ scalars true (back z 0) (back z 1) ∧ front z∈E.normalOpen ∧
      front z+(E.frame (extendVec (algebraMap k (Alg k)) h)).2∈E.normalOpen ∧
      pairedEndpointCoefficient E (back z 0) (back z 1) (extendVec (algebraMap k (Alg k)) h)
        (extendVec (algebraMap k (Alg k)) l) (front z)=0 := by
  let ι := algebraMap k (Alg k)
  let b := back z 0
  let r := back z 1
  let K := Alg k
  let V := normalCovector E.frame (extendVec ι l)
  let T : Vec K f := b • (fun i ↦ eval (front z) (E.H i))+r • (fun i ↦ eval (front z+(E.frame (extendVec ι h)).2) (E.H i))
  have orth : (∀ a,dot a T+dot (extendVec ι l) (E.frame.symm (a,0))=0) ↔ T+V=0 := by
    have scalar (a : Vec K f) : dot a T+dot (extendVec ι l) (E.frame.symm (a,0))=dot a (T+V) := by
      rw [endpoint_dualFrame]
      change a ⬝ᵥ T+(V ⬝ᵥ a+_ ⬝ᵥ 0)=a ⬝ᵥ (T+V)
      rw [dotProduct_zero,add_zero,dotProduct_comm V,dotProduct_add a T V]
    simp only [scalar]
    constructor
    · intro all
      exact funext fun i ↦ (single_one_dotProduct i (T+V)).symm.trans (all (Pi.single i 1))
    · intro eq a
      rw [eq];exact dotProduct_zero _
  change (_ ∧ _ ∧ (true=true → _) ∧ (∀ a,dot a T+dot (extendVec ι l) (E.frame.symm (a,0))=0)) ↔
    _ ∧ _ ∧ _ ∧ T+V=0
  simp only [true_implies,orth]

/-- Translation in the geometric free plane changes the original
two-endpoint phase by the coefficient at its actual reduced point. -/
theorem pairedBlockPhase_freeDelta (E : Endpoint k n f t) (h l x : Vec (Alg k) n) (a : Vec (Alg k) f)
    (b r : Alg k) :
    pairedBlockPhase (geometric E.F) b r h l (x+E.frame.symm (a,0))=
      dot a (pairedEndpointCoefficient E b r h l (E.frame x).2)+pairedBlockPhase (geometric E.F) b r h l x := by
  let u := E.frame.symm (a,0)
  let H (z : Vec (Alg k) t) (i : Fin f) := eval z (E.H i)
  have shift (y) : eval (y+u) (geometric E.F)=eval y (geometric E.F)+dot a (H (E.frame y).2) := by
    rw [E.eqn,E.eqn,map_add,show E.frame u=(a,0) from E.frame.apply_symm_apply _]
    change ((E.frame y).1+a) ⬝ᵥ H ((E.frame y).2+0)+eval ((E.frame y).2+0) E.G=
      (E.frame y).1 ⬝ᵥ H (E.frame y).2+_+a ⬝ᵥ H (E.frame y).2
    rw [add_zero,add_dotProduct];ring
  have freq : dot l u=dot a (normalCovector E.frame l) := by
    rw [show u=E.frame.symm (a,0) from rfl,endpoint_dualFrame]
    change _+_ ⬝ᵥ 0=_
    rw [dotProduct_zero,add_zero];exact dotProduct_comm .. 
  change b*eval (x+u) (geometric E.F)+r*eval (x+u+h) (geometric E.F)+dot l (x+u)=_
  rw [show x+u+h=x+h+u by abel,shift,shift]
  change _+l ⬝ᵥ (x+u)=a ⬝ᵥ (b • H (E.frame x).2+r • H ((E.frame x).2+(E.frame h).2)+normalCovector E.frame l)+_
  rw [dotProduct_add,show l ⬝ᵥ u=dot a (normalCovector E.frame l) from freq,map_add]
  rw [dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul]
  change _=(b*dot a (H (E.frame x).2)+r*dot a (H ((E.frame x).2+(E.frame h).2))+dot a (normalCovector E.frame l))+
    (b*eval x (geometric E.F)+r*eval (x+h) (geometric E.F)+dot l x)
  simp only [Prod.snd_add,dot,dotProduct]
  ring

/-- The domain is bounded before choosing the finite field, normal
frame, displacement, frequency or either endpoint mask. -/
theorem pairedEndpoint_reduced_complexity (n f t b : ℕ) :
    ∃ B,∀ (k : Type) [Field k] (E : Endpoint k n f t) (_ : LinearIndependent (Alg k) E.H),
      complexity E.openSet b → ∀ h l,complexity ((E.reduced h l true).domain 0) B := by
  let m := t+2
  let a := m+b
  let c := (n+m)+b
  let d := (t+f)+(t+2)+(f+5)+1
  let masks := a+c+a*c
  refine ⟨masks+d+masks*d,?_⟩
  intro k _ E indep orig h l
  let K := Alg k
  let ι := algebraMap k K
  let p := (E.frame (extendVec ι h)).2
  let v := normalCovector E.frame (extendVec ι l)
  let M := endpointNormalForms E indep
  let X := fullEndpointFiber M p v
  let T : Vec K (t+2) →ₗ[K] Vec K t := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 2)
  let L := E.frame.symm.toLinearMap.comp ((LinearMap.inr K (Vec K f) (Vec K t)).comp T)
  let shifted := {x | x+extendVec ι h∈E.openSet}
  let sum := (LinearMap.fst K (Vec K n) (Vec K (t+2))+L.comp (LinearMap.snd K (Vec K n) (Vec K (t+2)))).comp
    (splitEndpointCoordinates K n (t+2)).toLinearMap
  have shiftedComplex : complexity (L ⁻¹' shifted) c := by
    convert (complexity_linearPullback sum orig).fibre (extendVec ι h) using 1
    ext z
    change L z+extendVec ι h∈E.openSet ↔ sum (Fin.append (extendVec ι h) z)∈E.openSet
    have split : splitEndpointCoordinates K n (t+2) (Fin.append (extendVec ι h) z)=(extendVec ι h,z) :=
      Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _))
    change _ ↔ (splitEndpointCoordinates K n (t+2) (Fin.append (extendVec ι h) z)).1+
      L (splitEndpointCoordinates K n (t+2) (Fin.append (extendVec ι h) z)).2∈E.openSet
    rw [split,add_comm]
  have frame (z) : E.frame (L z)=(0,front z) := E.frame.apply_symm_apply _
  have first (z) : L z∈E.openSet ↔ front z∈E.normalOpen := by rw [E.open_eq,frame]
  have last (z) : L z∈shifted ↔ front z+p∈E.normalOpen := by
    change L z+extendVec ι h∈E.openSet ↔ _
    rw [E.open_eq,map_add,frame];rfl
  have cx : complexity X d := by
    have head : front (Fin.append p v)=p := funext (Fin.append_left p v)
    have tail : back (Fin.append p v)=v := funext (Fin.append_right p v)
    simpa only [fullEndpointFamily_fibre,head,tail] using (fullEndpointFamily_complexity M).fibre (Fin.append p v)
  have eq : (E.reduced h l true).domain 0=(L ⁻¹' E.openSet ∩ L ⁻¹' shifted) ∩ X := by
    ext z
    rw [pairedEndpoint_reduced_mem E h l z]
    simp only [Set.mem_inter_iff,Set.mem_preimage,first,last]
    change (scalars true _ _ ∧ _ ∧ _ ∧ _+v=0) ↔ (_ ∧ _) ∧
      back z 0*back z 1*(back z 0+back z 1)≠0 ∧ _ = -v
    simp only [scalars,ite_true,mul_ne_zero_iff,add_eq_zero_iff_eq_neg]
    tauto
  rw [eq]
  exact ((complexity_linearPullback L orig).inter shiftedComplex).inter cx

end DimensionGrowth
