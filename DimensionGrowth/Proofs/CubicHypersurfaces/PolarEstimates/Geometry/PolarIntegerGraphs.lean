/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarGraphCorrelation
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima

/-! A finite grid of integer graph matrices can be selected after the
shift, without changing the height constant or the original prime. -/

@[expose] public noncomputable section
open MvPolynomial NumberField Module Matrix
open scoped SchwartzMap Classical
namespace DimensionGrowth

/-- Original and reduced coordinate matrices share the same integer entries. -/
def polarIntegerGraph (R : Type) [Semiring R] {m s D : ℕ} (W : Matrix (Fin s) (Fin m) (Fin (D+1))) :
    Matrix (Fin s) (Fin m) R := Matrix.of fun j i ↦ ((W j i).val:R)

theorem boundedIntegerGraph_width (K : Type) [Field K] [NumberField K] (m s D : ℕ) (A : ℝ) (ao : 1≤A) :
    ∃ M ≥ A, ∀ B ≥ (0:ℝ), ∀ (W : Matrix (Fin s) (Fin m) (Fin (D+1))) (x : Vec (𝓞 K) m),
      (∀ i, integralWidth (x i:K) (A*B)) → ∀ j, integralWidth ((polarIntegerGraph (𝓞 K) W *ᵥ x) j:K) (M*B) := by
  let r := finrank ℚ K
  let H := (D:ℝ)^r
  let M := max A ((m:ℝ)^r*H*A)
  refine ⟨M,le_max_left ..,?_⟩
  intro B bp W x width j
  let a (i : Fin m) := ((W j i).val:K)
  have row : a∈integralBox K m H := by
    refine ⟨fun _ ↦ isIntegral_natCast _,?_⟩
    intro i v
    change v ((W j i).val:K)^r≤(D:ℝ)^r
    rw [v.map_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_of_lt_succ (W j i).isLt)) _
  let X (i : Fin m) := (x i:K)
  have input : X∈integralBox K m (A*B) := ⟨fun i ↦ (width i).1,fun i ↦ (width i).2⟩
  have value : ((polarIntegerGraph (𝓞 K) W *ᵥ x) j:K)=a ⬝ᵥ X := by
    simp [polarIntegerGraph,Matrix.mulVec,dotProduct,a,X]
  have estimate := integralDot_width (pow_nonneg (Nat.cast_nonneg D) r)
    (mul_nonneg (zero_le_one.trans ao) bp) row input
  rw [value]
  exact ⟨estimate.1,fun v ↦ (estimate.2 v).trans (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right ..) bp)⟩

/-- The characteristic threshold and the physical constant are chosen
before the particular bounded graph, equation or displacement. Only its
geometric leading-form tests remain to be supplied at this prime. -/
theorem polarSlice_integerGraphCorrelation (slice : Claim.polarSlice) (weil : Claim.smoothLeadingFormSum)
    (budget : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K]
    (m s D : ℕ) (hm : m∈[5,6]) (smooth : Bool) (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K))
    (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ)) (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (ao : 1≤A) :
    ∃ C ≥ (0:ℝ), ∃ p₀ : ℕ, ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (t : ℝ) (_ht : 0<t), t^(finrank ℚ K)=B →
      (∀ j (x : Vec (𝓞 K) j),cutoffProduct b u t x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
      ∀ (I J : Ideal (𝓞 K)) (_sm : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        ∀ [Fintype (𝓞 K ⧸ J)], p₀ < ringChar (𝓞 K ⧸ J) → Fintype.card (𝓞 K ⧸ J)=ringChar (𝓞 K ⧸ J) →
        ∀ (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 → ∀ (F : Poly (𝓞 K ⧸ J) (m+s)), F.IsHomogeneous 3 →
        ∀ h : Vec (𝓞 K) (m+s), (∀ i, h i∈I ∧ integralWidth (h i:K) (A*B)) →
        ∀ W : Matrix (Fin s) (Fin m) (Fin (D+1)),
        let red := Ideal.Quotient.mk J
        let L := (polarIntegerGraph (𝓞 K ⧸ J) W).mulVecLin
        let F' := linearPullback (polarGraphShear L) F
        let d := Fin.append (front (red ∘ h)) (back (red ∘ h)-L (front (red ∘ h)))
        let F₀ := freezeTrailing (0:Vec (𝓞 K ⧸ J) s) F'
        let Q₀ := freezeTrailing (0:Vec (𝓞 K ⧸ J) s) (polar F' d)
        F₀≠0 → Q₀≠0 → singularCone (geometric F₀)⊆{0} →
        affineDim {x | eval x (geometric Q₀)=0 ∧ eval x (geometric F₀)=0}=↑(m-2) →
        dimAtMost (singularCI ![geometric Q₀,geometric F₀]) 1 →
        (smooth=true → singularCI ![geometric Q₀,geometric F₀] ⊆ {0}) →
        ∀ f : Vec (𝓞 K) (m+s) →₀ ℝ, (∀ y,f y=cutoffProduct b u t y*centeredReal F (red ∘ y)) →
        |finiteShiftPair f f h| ≤ C*B^((s:ℝ)+polarSliceExponent m smooth) := by
  obtain ⟨M,am,columns⟩ := boundedIntegerGraph_width K m s D A ao
  obtain ⟨c,cp,p,B₁,count⟩ := polarSlice_graphCorrelation slice weil budget K m s hm smooth b u w hw M (ao.trans am)
  refine ⟨c,cp,p,max 1 B₁,?_⟩
  intro B high t ht vol width I J sm big distinct
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ char prime ψ nontriv F hom h box W red L
  have bp := zero_le_one.trans ((le_max_left ..).trans high)
  have widen {x : 𝓞 K} (hx : integralWidth (x:K) (A*B)) : integralWidth (x:K) (M*B) :=
    ⟨hx.1,fun v ↦ (hx.2 v).trans (mul_le_mul_of_nonneg_right am bp)⟩
  let S := polarIntegerGraph (𝓞 K) W
  have reduced : S.map red = polarIntegerGraph (𝓞 K ⧸ J) W := by
    ext j i
    change red ((W j i).val:𝓞 K)=((W j i).val:𝓞 K ⧸ J)
    exact map_natCast red _
  exact count B ((le_max_right ..).trans high) t ht vol (fun j x hx i ↦ widen (width j x hx i))
    I J sm big distinct char prime ψ nontriv F hom h (fun i ↦ ⟨(box i).1,widen (box i).2⟩)
    (S.mulVecLin) L (fun x ↦ (funext (red.map_mulVec S x)).trans (by rw [reduced];rfl))
    (fun x hit ↦ columns B bp W x ((shiftProduct_unit_width b u w hw t ht (front h) (A*B) (width m)).2 x hit))

end DimensionGrowth
