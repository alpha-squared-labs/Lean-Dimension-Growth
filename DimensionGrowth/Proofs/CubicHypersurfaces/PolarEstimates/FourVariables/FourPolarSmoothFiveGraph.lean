/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSmoothFiveSum
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarIsolatedFiveSum
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarBoundedGraph

/-! The first two per-displacement exponents in the polar pencil estimates in singular codimension
four. Both estimates use the same bounded graph, original archimedean weight, and
exceptional-offset count. -/

@[expose] public noncomputable section
open MvPolynomial NumberField Module Matrix Filter
open scoped Classical SchwartzMap Topology
namespace DimensionGrowth

abbrev fourPolarSmoothProjectiveModel {k : Type} [Field k] (S : Set (Vec k 5)) : Prop :=
  fourPolarGraphProjectiveModel false S

def fourPolarFiveGoodExponent (isolated : Bool) : ℝ := if isolated then 2 else 9/5

private theorem fourPolar_fiveGoodOriginalSum (isolated : Bool) (sections : Claim.allGeometricSections)
    (marmon : Claim.affineCompleteIntersection) (weil : Claim.smoothLeadingFormSum)
    (budget : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K]
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ)) (A : ℝ) (ao : 1≤A) :
    ∃ U ≥ (0:ℝ), ∃ p₀ : ℕ, ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (t : ℝ) (ht : 0<t), t^(finrank ℚ K)=B →
      ∀ (I J : Ideal (𝓞 K)) (_small : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))),
        I≠J →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        ∀ [Fintype (𝓞 K ⧸ J)], p₀<ringChar (𝓞 K ⧸ J) → Fintype.card (𝓞 K ⧸ J)=ringChar (𝓞 K ⧸ J) →
        ∀ (q f : Poly (𝓞 K ⧸ J) 5) (Q F : Poly (𝓞 K ⧸ J) 6) (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 →
          q.totalDegree=2 → f.totalDegree=3 → smoothTop f →
          affineDim {x | eval x (atInfinity q)=0 ∧ eval x (atInfinity f)=0}=3 →
          dimAtMost (singularCI ![atInfinity q,atInfinity f]) (if isolated then 1 else 0) →
          Q.IsHomogeneous 2 → F.IsHomogeneous 3 → fourPolarGraphProjectiveCondition isolated (geometric Q) (geometric F) →
          (∀ x, (eval (Fin.snoc x 1) Q=0 ∧ eval (Fin.snoc x 1) F=0) ↔ (eval x q=0 ∧ eval x f=0)) →
          ∀ h : Vec (𝓞 K) 5, (∀ i,h i∈I ∧ integralWidth (h i:K) (A*B)) →
          ∀ l : Vec (𝓞 K ⧸ J) 5, let red := Ideal.Quotient.mk J
          ‖∑' x,shiftProduct b w t ht h x*((centered (f+q) Set.univ (red ∘ x) *
              centered f Set.univ (red ∘ x))*ψ (dot l (red ∘ x)))‖ ≤ U*B^(fourPolarFiveGoodExponent isolated) := by
  cases isolated with
  | false => exact fourPolar_smoothFive_originalSum sections marmon weil budget K b w A ao
  | true =>
    obtain ⟨U,up,p,B₀,rows⟩ := fourPolar_isolatedFive_originalSum sections marmon weil budget K b w A ao
    refine ⟨U,up,p,B₀,?_⟩
    intro B high t ht vol I J small big distinct
    let : J.IsMaximal := big.2.1.isMaximal big.1
    let _ := Ideal.Quotient.field J
    intro _ char prime q f Q F ψ nontriv qdeg fdeg top dim inf quad cub proj
    exact rows B high t ht vol I J small big distinct char prime q f Q F ψ nontriv qdeg fdeg top dim inf
      quad cub proj.1 proj.2

/-- The original correlation for a bounded graph satisfying the corresponding infinity and projective tests. -/
theorem fourPolar_five_graphCorrelation (isolated : Bool) (sections : Claim.allGeometricSections)
    (marmon : Claim.affineCompleteIntersection) (slice : Claim.polarSlice)
    (weil : Claim.smoothLeadingFormSum) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (s D d : ℕ)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (A : ℝ) (ao : 1≤A) :
    ∃ C ≥ (0:ℝ), ∃ p₀ : ℕ, ∃ B₀ : ℝ, ∀ B ≥ B₀,
      ∀ (I J : Ideal (𝓞 K)) (_small : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ [Fintype (𝓞 K ⧸ J)], p₀<ringChar (𝓞 K ⧸ J) → Fintype.card (𝓞 K ⧸ J)=ringChar (𝓞 K ⧸ J) →
      ∀ (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 → ∀ (F : Poly (𝓞 K) (5+(s+1))), F.IsHomogeneous 3 →
      ∀ h : Vec (𝓞 K) (5+(s+1)), (∀ i,h i∈I ∧ integralWidth (h i:K) (A*B)) →
      ∀ W : Matrix (Fin (s+1)) (Fin 5) (Fin (D+1)),
      let red := Ideal.Quotient.mk J
      let L := (polarIntegerGraph (𝓞 K ⧸ J) W).mulVecLin
      let G := linearPullback (polarGraphShear L) (map red F)
      let v := Fin.append (front (red ∘ h)) (back (red ∘ h)-L (front (red ∘ h)))
      let f₀ := freezeTrailing (0:Vec (𝓞 K ⧸ J) (s+1)) G
      let q₀ := freezeTrailing (0:Vec (𝓞 K ⧸ J) (s+1)) (polar G v)
      f₀≠0 → q₀≠0 → singularCone (geometric f₀)⊆{0} →
      affineDim {x | eval x (geometric q₀)=0 ∧ eval x (geometric f₀)=0}=3 →
      fourPolarGraphInfinity isolated (geometric q₀) (geometric f₀) →
      ∀ E : Poly (Alg (𝓞 K ⧸ J)) (s+1), E≠0 → E.totalDegree≤d →
      (∀ z : Vec (𝓞 K ⧸ J) (s+1), eval (algebraMap _ _ ∘ z) E≠0 →
        fourPolarGraphProjectiveModel isolated {x | eval (Fin.append x z) G=0 ∧ eval (Fin.append x z+v) G=0}) →
      |corr F J B h|≤C*B^(((s+1:ℕ):ℝ)+fourPolarFiveGoodExponent isolated) := by
  apply fourPolar_boundedGraphCorrelation K 5 s D d isolated (fourPolarFiveGoodExponent isolated)
    (polarSliceExponent 5 (!isolated)) (by cases isolated <;> norm_num [fourPolarFiveGoodExponent,polarSliceExponent]) b A ao
  intro u w P po hw cut M mo
  obtain ⟨g,gp,p,B₁,good⟩ := fourPolar_fiveGoodOriginalSum isolated sections marmon weil budget K b w M mo
  obtain ⟨e,ep,q,B₂,bad⟩ := polarSlice_originalSum slice weil budget K 5 (by simp) (!isolated) b w M mo
  refine ⟨g,gp,e,ep,max p q,max B₁ B₂,?_⟩
  intro B high t tp vol I J small big distinct
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ large prime a f ψ nontriv ad fd top ydim ys h shift l
  have cleanIf : (!isolated)=true → singularCI ![atInfinity a,atInfinity f]⊆{0} := by
    cases isolated <;> simp_all only [fourPolarGraphInfinity,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false,true_implies,false_implies]
  have cutoff : dimAtMost (singularCI ![atInfinity a,atInfinity f]) (if isolated then 1 else 0) := by
    cases isolated with
    | false => exact dimAtMost_zero_of_finite ((Set.finite_singleton _).subset (cleanIf rfl))
    | true => exact ys
  have atMostOne : dimAtMost (singularCI ![atInfinity a,atInfinity f]) 1 := by
    cases isolated with
    | false => exact dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost cutoff).trans (by norm_num))
    | true => exact cutoff
  refine ⟨bad B ((le_max_right ..).trans high) t tp vol I J small big distinct ((le_max_right ..).trans_lt large) prime
    a f ψ nontriv ad fd top ydim atMostOne cleanIf h shift l,?_⟩
  rintro ⟨Q,H,hQ,hH,proj,model⟩
  exact good B ((le_max_left ..).trans high) t tp vol I J small big distinct ((le_max_left ..).trans_lt large) prime
    a f Q H ψ nontriv ad fd top ydim cutoff hQ hH proj model h shift l

/-- A uniform B^(n-16/5) correlation once an admissible five-variable
graph at the original prime is specified. The equation for exceptional
offsets may depend on the graph, the displacement and the cubic. -/
theorem fourPolar_smoothFive_graphCorrelation (sections : Claim.allGeometricSections)
    (marmon : Claim.affineCompleteIntersection) (slice : Claim.polarSlice)
    (weil : Claim.smoothLeadingFormSum) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (s D d : ℕ)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (A : ℝ) (ao : 1≤A) :
    ∃ C ≥ (0:ℝ), ∃ p₀ : ℕ, ∃ B₀ : ℝ, ∀ B ≥ B₀,
      ∀ (I J : Ideal (𝓞 K)) (_small : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ [Fintype (𝓞 K ⧸ J)], p₀<ringChar (𝓞 K ⧸ J) → Fintype.card (𝓞 K ⧸ J)=ringChar (𝓞 K ⧸ J) →
      ∀ (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 → ∀ (F : Poly (𝓞 K) (5+(s+1))), F.IsHomogeneous 3 →
      ∀ h : Vec (𝓞 K) (5+(s+1)), (∀ i,h i∈I ∧ integralWidth (h i:K) (A*B)) →
      ∀ W : Matrix (Fin (s+1)) (Fin 5) (Fin (D+1)),
      let red := Ideal.Quotient.mk J
      let L := (polarIntegerGraph (𝓞 K ⧸ J) W).mulVecLin
      let G := linearPullback (polarGraphShear L) (map red F)
      let v := Fin.append (front (red ∘ h)) (back (red ∘ h)-L (front (red ∘ h)))
      let f₀ := freezeTrailing (0:Vec (𝓞 K ⧸ J) (s+1)) G
      let q₀ := freezeTrailing (0:Vec (𝓞 K ⧸ J) (s+1)) (polar G v)
      f₀≠0 → q₀≠0 → singularCone (geometric f₀)⊆{0} →
      affineDim {x | eval x (geometric q₀)=0 ∧ eval x (geometric f₀)=0}=3 →
      singularCI ![geometric q₀,geometric f₀]⊆{0} →
      ∀ E : Poly (Alg (𝓞 K ⧸ J)) (s+1), E≠0 → E.totalDegree≤d →
      (∀ z : Vec (𝓞 K ⧸ J) (s+1), eval (algebraMap _ _ ∘ z) E≠0 →
        fourPolarSmoothProjectiveModel {x | eval (Fin.append x z) G=0 ∧ eval (Fin.append x z+v) G=0}) →
      |corr F J B h|≤C*B^(((s+1:ℕ):ℝ)+9/5) := by
  exact fourPolar_five_graphCorrelation false sections marmon slice weil budget K s D d b A ao

end DimensionGrowth
