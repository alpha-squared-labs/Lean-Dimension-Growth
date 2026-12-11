/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveNonoppositeCentre
public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents

/-! Top-degree coefficient frequencies of the actual masked nonopposite
fibre in the five-output presentation, with arbitrary residual cubic. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}
local notation "Ω" => Alg k

/-- The five coefficient directions and four normal covariables in the
reduced phase are paired against this polynomial map. -/
@[expose] def planeConicFiveEndpointCoefficients (E : Endpoint k n 5 4) (h : Vec k n)
    (z : Vec Ω (4+2)) : Vec Ω (5+4) :=
  let p := (E.frame (extendVec (algebraMap k Ω) h)).2
  Fin.append (back z 1 • fun i ↦ eval (front z+p) (E.H i)) (front z)

/-- Both actual marked endpoint opens ensure the two scalars are
recoverable from the coefficient image. -/
theorem planeConicFive_endpointCoefficients_injOn (E : Endpoint k n 5 4) (A : Mat Ω 3)
    (out : ∀ x,(fun i ↦ eval x (E.H i))=planeConicFiveValues A x)
    (marked : ∀ x∈E.normalOpen,x 0≠0) (h l : Vec k n) :
    Set.InjOn (planeConicFiveEndpointCoefficients E h) ((E.reduced h l true).domain 0) := by
  let H := fun x : Vec Ω 4 ↦ fun i ↦ eval x (E.H i)
  let p := (E.frame (extendVec (algebraMap k Ω) h)).2
  have active (x) (hx : x∈E.normalOpen) : H x≠0 := by
    intro dead
    have sqr : x 0*x 0=0 := congrFun ((out x).symm.trans dead) (0:Fin 4).succ
    exact (mul_ne_zero (marked x hx) (marked x hx)) sqr
  intro z hz q hq coeff
  obtain ⟨_,_,_,relZ⟩ := (pairedEndpoint_reduced_mem E h l z).mp hz
  obtain ⟨_,left,right,relQ⟩ := (pairedEndpoint_reduced_mem E h l q).mp hq
  have same : front (n:=2) z=front q := funext fun i ↦ by
    simpa only [planeConicFiveEndpointCoefficients,Fin.append_right] using congrFun coeff (i.natAdd 5)
  have sr : back z 1 • H (front z+p)=back q 1 • H (front q+p) := funext fun i ↦ by
    simpa only [planeConicFiveEndpointCoefficients,Fin.append_left] using congrFun coeff (i.castAdd 4)
  rw [same] at sr
  have r := smul_left_injective Ω (active _ right) sr
  unfold pairedEndpointCoefficient at relZ relQ
  rw [same,r] at relZ
  have b : back z 0=back q 0 := smul_left_injective Ω (active _ left)
    (add_right_cancel (add_right_cancel (relZ.trans relQ.symm)))
  have scal : back z= (back q : Vec Ω 2) := funext fun i ↦ by fin_cases i <;> assumption
  calc z = Fin.append (front z : Vec Ω 4) (back z : Vec Ω 2) := Fin.append_castAdd_natAdd.symm
       _ = Fin.append (front q) (back q) := by rw [same,scal]
       _ = q := Fin.append_castAdd_natAdd

private def coefficientPolys (E : Endpoint k n 5 4) (h : Vec k n) : Fin (5+4) → Poly Ω (4+2) :=
  let p := (E.frame (extendVec (algebraMap k Ω) h)).2
  let shift := fun j : Fin 4 ↦ X (j.castAdd 2)+C (p j)
  Fin.addCases (fun i ↦ X ((1:Fin 2).natAdd 4)*aeval shift (E.H i)) (fun j ↦ X (j.castAdd 2))

private theorem coefficientPolys_eval (E : Endpoint k n 5 4) (h : Vec k n) (z : Vec Ω (4+2)) :
    (fun i ↦ eval z (coefficientPolys E h i))=planeConicFiveEndpointCoefficients E h z := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    simp only [coefficientPolys,Fin.addCases_left,map_mul,eval_X,planeConicFiveEndpointCoefficients,Fin.append_left,
      Pi.smul_apply,smul_eq_mul]
    congr 1
    change aeval (R:=Ω) z (aeval _ _) = _
    rw [comp_aeval_apply,aeval_eq_eval]
    apply congrArg (fun v : Vec Ω 4 ↦ eval v (E.H i))
    funext j
    simp [front]
  | right j => simp [coefficientPolys,planeConicFiveEndpointCoefficients,front]

/-- The frequency codimension improves with the affine span of the
coefficient map on every top component of the actual fibre. -/
theorem planeConicFive_topLevel_of_span (E : Endpoint k n 5 4) (h : Vec k n)
    (S : Set (Vec Ω (4+2))) {e j : ℕ} (pos : 0<e) (dim : affineDim S=e) (P : Poly Ω (4+2))
    (span : ∀ C,topComponent S C e → j≤finrank Ω (outputDirections (planeConicFiveEndpointCoefficients E h) C)) :
    codimAtLeast {w : Vec Ω (5+4) | ∃ c : Ω,
      affineDim {z∈S | eval z P+dot w (planeConicFiveEndpointCoefficients E h z)=c}=e} j := by
  let D := planeConicFiveEndpointCoefficients E h
  apply fourier_topSupport_codim S dim (fun z ↦ eval z P) D
  · intro w hw
    let Q := P+∑ i,C (w i)*(coefficientPolys E h i)
    have val (z) : eval z Q=eval z P+dot w (D z) := by
      change _=eval z P+dot w (planeConicFiveEndpointCoefficients E h z)
      rw [←coefficientPolys_eval]
      simp [Q,dot]
    obtain ⟨c,eq⟩ := hw
    obtain ⟨C,top,con⟩ := (fullPhaseLevel_iff_component S Q dim pos).mp
      ⟨c,by simpa only [val] using eq⟩
    exact ⟨C,top,fun x hx y hy ↦ (val x).symm.trans ((con x hx y hy).trans (val y))⟩
  exact span

/-- At a fixed displacement and normal frequency, a full-dimensional
scalar level costs at least the fibre dimension in the remaining nine
frequencies. This applies to each constructible part of the actual mask. -/
theorem planeConicFive_nonoppositeTopFrequencies (E : Endpoint k n 5 4) (A : Mat Ω 3)
    (out : ∀ x,(fun i ↦ eval x (E.H i))=planeConicFiveValues A x)
    (marked : ∀ x∈E.normalOpen,x 0≠0) (h l : Vec k n) (S : Set (Vec Ω (4+2)))
    (inc : S ⊆ (E.reduced h l true).domain 0) (size : ∃ b,complexity S b)
    {e : ℕ} (pos : 0<e) (dim : affineDim S=e) (P : Poly Ω (4+2)) :
    codimAtLeast {w : Vec Ω (5+4) | ∃ c : Ω,
      affineDim {z∈S | eval z P+dot w (planeConicFiveEndpointCoefficients E h z)=c}=e} e := by
  let D := planeConicFiveEndpointCoefficients E h
  apply planeConicFive_topLevel_of_span E h S pos dim P
  intro C top
  have inj := (planeConicFive_endpointCoefficients_injOn E A out marked h l).mono inc
  have fin (v : Vec Ω (5+4)) :
      {x | x∈S ∧ (fun i ↦ eval x (coefficientPolys E h i))=v}.Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    exact inj hx.1 hy.1 ((coefficientPolys_eval E h x).symm.trans
      (hx.2.trans (hy.2.symm.trans (coefficientPolys_eval E h y))))
  have f : (fun x i ↦ eval x (coefficientPolys E h i))=D := funext (coefficientPolys_eval E h)
  change e≤finrank Ω (outputDirections D C)
  rw [←f]
  exact finiteOutput_topComponent_span S C _ size dim top fin

end DimensionGrowth
