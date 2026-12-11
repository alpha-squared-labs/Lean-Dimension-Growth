/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarResidueGraphs
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSmoothFiveGraph
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSliceGeometry
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! The first two pointwise strata of `Claim.fourPolarRows`, on the original weighted correlation
and original displacement over an arbitrary fixed number field. -/

public noncomputable section
open MvPolynomial Matrix NumberField Module Filter
open scoped Classical Topology
namespace DimensionGrowth

private theorem five_geometricGraphs (isolated : Bool) (s : ℕ) :
    ∃ D d : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k], D<ringChar k →
      ∀ (q f : Poly k (5+(s+1))) (Q F : Poly k ((5+(s+1))+1)),
        q.IsHomogeneous 2 → f.IsHomogeneous 3 → Q.IsHomogeneous 2 → F.IsHomogeneous 3 →
        dimAtMost (singularCone f) (s+1:ℕ) → dimAtMost (singularCI ![q,f]) (s+(if isolated then 2 else 1):ℕ) →
        dimAtMost (singularCI ![Q,F]) (s+(if isolated then 2 else 1):ℕ) → (isolated=true → dimAtMost (fourPolarCommonCritical Q F) (s+1:ℕ)) →
        ∃ u : Fin (5*(s+1)) → Fin (D+1),
          let U := fun j ↦ ((u j).val:k)
          let L := chartSectionMap finSumFinEquiv U
          let a := linearPullback L q
          let g := linearPullback L f
          a≠0 ∧ g≠0 ∧ singularCone g⊆{0} ∧
          affineDim {x | eval x a=0 ∧ eval x g=0}=3 ∧ fourPolarGraphInfinity isolated a g ∧
          ∃ E : Poly k (s+1), E≠0 ∧ E.totalDegree≤d ∧ ∀ z,eval z E≠0 →
            let J := chartSectionMap (fourPolarProjectiveIndex 5 (s+1)) (polarGraphWithOffset U z)
            fourPolarGraphProjectiveCondition isolated (linearPullback J Q) (linearPullback J F) := by
  cases isolated with
  | false =>
    obtain ⟨D,d,run⟩ := fourPolar_simultaneousSmoothFiveGraphs s
    exact ⟨D,d,fun k _ _ ch q f Q F hq hf quad cub fs zs xs _ ↦ run k ch q f Q F hq hf quad cub fs zs xs⟩
  | true =>
    obtain ⟨D,d,run⟩ := fourPolar_simultaneousIsolatedFiveGraphs s
    exact ⟨D,d,fun k _ _ ch q f Q F hq hf quad cub fs zs xs common ↦
      run k ch q f Q F hq hf quad cub fs zs xs (common rfl)⟩

private theorem five_residueGraph (isolated : Bool) (s : ℕ) : ∃ D d p : ℕ, ∀ (k : Type) [Field k], p<ringChar k →
    ∀ (F : Poly k (5+(s+1))) (h : Vec k (5+(s+1))), F.IsHomogeneous 3 →
    let v₀ := algebraMap k (Alg k) ∘ h
    dimAtMost (singularCone (geometric F)) (s+1:ℕ) →
    dimAtMost (polarInfinity (geometric F) v₀) (s+(if isolated then 2 else 1):ℕ) →
    dimAtMost (singularCI (midpoint (geometric F) v₀)) (s+(if isolated then 2 else 1):ℕ) →
    (isolated=true → eval v₀ (geometric F)≠0 ∨ gradientAt (geometric F) v₀≠0) →
    ∃ W : Matrix (Fin (s+1)) (Fin 5) (Fin (D+1)),
      let L := (polarIntegerGraph k W).mulVecLin
      let G := linearPullback (polarGraphShear L) F
      let v := Fin.append (front h) (back h-L (front h))
      let f := freezeTrailing (0:Vec k (s+1)) G
      let q := freezeTrailing (0:Vec k (s+1)) (polar G v)
      f≠0 ∧ q≠0 ∧ singularCone (geometric f)⊆{0} ∧
      affineDim {x | eval x (geometric q)=0 ∧ eval x (geometric f)=0}=3 ∧
      fourPolarGraphInfinity isolated (geometric q) (geometric f) ∧
      ∃ E : Poly (Alg k) (s+1), E≠0 ∧ E.totalDegree≤d ∧
      ∀ z : Vec k (s+1), eval (algebraMap _ _ ∘ z) E≠0 →
        fourPolarGraphProjectiveModel isolated {x | eval (Fin.append x z) G=0 ∧ eval (Fin.append x z+v) G=0} := by
  exact fourPolar_residueGraph_of_tests isolated 5 s (five_geometricGraphs isolated s)

private theorem five_pointwiseRow (isolated : Bool) (sections : Claim.allGeometricSections) (marmon : Claim.affineCompleteIntersection)
    (slice : Claim.polarSlice) (weil : Claim.smoothLeadingFormSum) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n b : ℕ) (ambient : n=b+6) :
    ∃ C ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K))
      (_small : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), J.absNorm.Prime → I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n), F.IsHomogeneous 3 → let red := Ideal.Quotient.mk J
      let G := geometric (map red F)
      dimAtMost (singularCone G) (b+1:ℕ) → ∀ h∈shiftPool (K:=K) n I B,
        fourPolarSliceGeometry G b (algebraMap _ _ ∘ (red ∘ h)) (if isolated then 1 else 0) → |corr F J B h|≤C*B^((n:ℝ)-5+fourPolarFiveGoodExponent isolated) := by
  have size : n=5+(b+1) := by omega
  clear ambient
  subst n
  obtain ⟨D,d,p,graph⟩ := five_residueGraph isolated b
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨C,cp,q,B₁,estimate⟩ := fourPolar_five_graphCorrelation isolated sections marmon slice weil budget K b D d basis 1 le_rfl
  obtain ⟨B₂,threshold⟩ := eventually_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)).eventually_gt_atTop (max p q:ℕ))
  refine ⟨C,cp,max B₁ B₂,?_⟩
  intro B high I J small big prime distinct
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  let k := 𝓞 K ⧸ J
  have card : Fintype.card k=J.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have char : ringChar k=Fintype.card k := ringChar.eq_iff.mpr
    ((CharP.charP_iff_prime_eq_zero (card.symm ▸ prime)).mpr (Nat.cast_card_eq_zero k))
  have highChar : max p q<ringChar k := by
    rw [char,card]
    exact_mod_cast (threshold B ((le_max_right ..).trans high)).trans_le big.2.2.1
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nontriv : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  intro F hom red G size h inside geometry
  obtain ⟨W,nf,nq,smooth,dim,clean,E,ne,de,offset⟩ := graph k ((le_max_left ..).trans_lt highChar)
    (map red F) (red ∘ h) (hom.map _) size (by cases isolated <;> simpa [fourPolarSliceGeometry] using geometry.2.1)
    (by cases isolated <;> simpa [fourPolarSliceGeometry,add_assoc] using geometry.1)
    (by intro active;subst isolated;exact geometry.2.2 (Or.inl rfl))
  have shift (i) : h i∈I ∧ integralWidth (h i:K) (1*B) := ⟨inside.1 i,inside.2.1 i,fun v ↦ by
    simpa using inside.2.2 i v⟩
  have bound := estimate B ((le_max_left ..).trans high) I J small big distinct ((le_max_right ..).trans_lt highChar) char.symm
    ψ nontriv F hom h shift W nf nq smooth dim clean E ne de offset
  have exponent : (((5+(b+1):ℕ):ℝ)-5+fourPolarFiveGoodExponent isolated)=((b+1:ℕ):ℝ)+fourPolarFiveGoodExponent isolated := by push_cast;ring
  rw [exponent]
  exact bound


/-- Every shift in the first geometric stratum has the required pointwise
size before any counting over displacements. No good-prime avoidance
factor in addition to the given prime norm and geometry is needed. -/
theorem fourPolar_firstRow (sections : Claim.allGeometricSections) (marmon : Claim.affineCompleteIntersection)
    (slice : Claim.polarSlice) (weil : Claim.smoothLeadingFormSum) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n b : ℕ) (ambient : n=b+6) :
    ∃ C ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K))
      (_small : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), J.absNorm.Prime → I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n), F.IsHomogeneous 3 → let red := Ideal.Quotient.mk J
      let G := geometric (map red F)
      dimAtMost (singularCone G) (b+1:ℕ) → ∀ h∈shiftPool (K:=K) n I B,
        fourPolarSliceGeometry G b (algebraMap _ _ ∘ (red ∘ h)) 0 → |corr F J B h|≤C*B^((n:ℝ)-16/5) := by
  simpa only [Bool.false_eq_true,ite_false,show (n:ℝ)-5+fourPolarFiveGoodExponent false=(n:ℝ)-16/5 by unfold fourPolarFiveGoodExponent; norm_num; ring] using
    five_pointwiseRow false sections marmon slice weil budget K n b ambient

/-- Every displacement in the isolated five-variable stratum already has the required original correlation bound. -/
theorem fourPolar_secondRow (sections : Claim.allGeometricSections) (marmon : Claim.affineCompleteIntersection)
    (slice : Claim.polarSlice) (weil : Claim.smoothLeadingFormSum) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n b : ℕ) (ambient : n=b+6) :
    ∃ C ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K))
      (_small : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), J.absNorm.Prime → I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n), F.IsHomogeneous 3 → let red := Ideal.Quotient.mk J
      let G := geometric (map red F)
      dimAtMost (singularCone G) (b+1:ℕ) → ∀ h∈shiftPool (K:=K) n I B,
        fourPolarSliceGeometry G b (algebraMap _ _ ∘ (red ∘ h)) 1 → |corr F J B h|≤C*B^((n:ℝ)-3) := by
  simpa only [ite_true,show (n:ℝ)-5+fourPolarFiveGoodExponent true=(n:ℝ)-3 by unfold fourPolarFiveGoodExponent; norm_num; ring] using
    five_pointwiseRow true sections marmon slice weil budget K n b ambient

end DimensionGrowth
