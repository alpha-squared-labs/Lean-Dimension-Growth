/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineElevenThreeWeights
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import Mathlib.Algebra.MvPolynomial.Funext

/-! The three independent polar outputs in the remaining ternary
system on the original arithmetic quotient frame. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem elevenWeight_cheapSevenCount (K : Type) [Field K] [NumberField K] (A : ℝ) (one : 1≤A) :
    ∃ M≥(1:ℝ),withEpsilon K 11 (fun F B ↦ singularCodim F 3 ∧ effective F=9 ∧ coeffHeight F≤B^(19/25:ℝ) ∧
      shortFree F (M*B) ∧ ∃ (G : Poly K 9) (w : Vec ℝ 9),quotientFrame F A G w ∧
      1<w (Tuple.sort w 0)+2*w (Tuple.sort w 7) ∧ (∑ i : Fin 7,w (Tuple.sort w (i.castAdd 2)))≤50/19) := by
  obtain ⟨D,du,spaces⟩ := elevenWeight_singularRows K 7 (by decide) A (50/19) one (by norm_num)
  obtain ⟨N,nu,low⟩ := fourSpaceLowPencil_projective K 11 (by decide) D du
  obtain ⟨P,pu,regular⟩ := finiteLowPolarCuts_projective K 11 7 (by decide) D 4 du (by norm_num)
  let M := max N P
  refine ⟨M,nu.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := (low.union regular) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨cod,eff,upper,free,G,w,frame,heavy,cheap⟩
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have shrink {r : ℝ} (small : r≤M) : shortFree F (r*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right small bp.le)⟩
  obtain ⟨S,dim,sing,rk,ht⟩ := spaces geo eff frame heavy cheap
  have r : directionalRank F S=2 := by omega
  have price : planeHeight S≤D*B^(2:ℝ) := by
    apply ht.trans (mul_le_mul_of_nonneg_left _ (zero_le_one.trans du))
    calc _ ≤ (B^(19/25:ℝ))^(50/19:ℝ) := Real.rpow_le_rpow (Height.mulHeight_pos _).le upper (by norm_num)
         _ = _ := by rw [←Real.rpow_mul bp.le];norm_num
  apply count F geo B two
  by_cases high : ∃ h∈S,3≤effective (polar F h)
  · refine Or.inr ⟨shrink (le_max_right ..),S,dim,sing,?_,finiteLowPolarCuts_of_pencil geo.1 S r high⟩
    convert price using 2;norm_num
  have coeff := upper.trans ((Real.rpow_le_rpow_of_exponent_le one (by norm_num : (19/25:ℝ)≤1)).trans_eq (Real.rpow_one B))
  exact Or.inl ⟨cod,by omega,coeff,shrink (le_max_left ..),S,by omega,price,sing,r,fun h hh ↦
    le_of_not_gt fun bad ↦ high ⟨h,hh,bad⟩⟩

@[expose] def fiveSingleLineElevenTernaryRemaining (K : Type) [Field K] [NumberField K] (A D E M : ℝ) : Family K 11 :=
  fun F B ↦ fiveSingleLineElevenNoPencil K A D E M F B ∧ ∀ (G : Poly K 9) (w : Vec ℝ 9),
    quotientFrame F A G w → w (Tuple.sort w 0)+2*w (Tuple.sort w 5)≤1 → 1<w (Tuple.sort w 0)+2*w (Tuple.sort w 6) →
      let σ := Tuple.sort w
      2*w (σ 1)+w (σ 6)≤1 ∧ 50/19<(∑ i : Fin 7,w (σ (i.castAdd 2))) ∧
      Submodule.span K (Set.range (fun i : Fin 3 ↦ pderiv (σ (Fin.natAdd 6 i)) G))≤elevenThreeHeavySpan K σ

/-- Besides the at-most-one-direction range the only remaining systems
are three-dimensional subspaces of the four indicated ternary monomials. -/
theorem fiveSingleLineFinite_eleven_iff_ternaryRemaining (seven : Claim.cubicSevenfolds) (K : Type) [Field K] [NumberField K] :
    fiveSingleLineMiddleCount K 11 (singleLineRankOneModel 5) 4 ↔
      ∀ A≥(1:ℝ),∀ D≥(1:ℝ),∀ E≥(1:ℝ),∃ M≥(1:ℝ),withEpsilon K 11 (fiveSingleLineElevenTernaryRemaining K A D E M) := by
  rw [fiveSingleLineFinite_eleven_iff_noPencil seven K]
  constructor
  · intro all A ha D hd E he
    obtain ⟨M,mu,ct⟩ := all A ha D hd E he
    exact ⟨M,mu,ct.monoFamily fun _ _ _ h ↦ h.1⟩
  intro all A ha D hd E he
  obtain ⟨N,nu,cheap⟩ := elevenWeight_cheapSevenCount K A ha
  obtain ⟨V,vu,invar⟩ := elevenThreeHeavy_invariantCount K A ha
  obtain ⟨R,ru,rest⟩ := all A ha D hd E he
  let M := max N (max V R)
  have nm : N≤M := le_max_left ..
  have vm : V≤M := (le_max_left ..).trans (le_max_right ..)
  have rm : R≤M := (le_max_right ..).trans (le_max_right ..)
  refine ⟨M,nu.trans nm,fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := (cheap.union (invar.union rest)) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨⟨⟨cod,model,lower,upper,free,four,five,frame⟩,allFrames⟩,noPencil⟩
  have bp : 0<B := by linarith
  have shrink {r : ℝ} (small : r≤M) : shortFree F (r*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right small bp.le)⟩
  apply count F geo B two
  by_cases small : ∃ (G : Poly K 9) (w : Vec ℝ 9),quotientFrame F A G w ∧
      1<w (Tuple.sort w 0)+2*w (Tuple.sort w 7) ∧ (∑ i : Fin 7,w (Tuple.sort w (i.castAdd 2)))≤50/19
  · obtain ⟨Q,forms,_,finite,_,_⟩ := (show singleLineRankOneModel 5 F from model)
    exact Or.inl ⟨cod,genericallyFiniteNormal_effective geo.1 Q forms finite,upper.le,shrink nm,small⟩
  right
  by_cases full : ∃ (G : Poly K 9) (w : Vec ℝ 9),quotientFrame F A G w ∧
      w (Tuple.sort w 0)+2*w (Tuple.sort w 5)≤1 ∧ 1<w (Tuple.sort w 0)+2*w (Tuple.sort w 6) ∧
      1<2*w (Tuple.sort w 1)+w (Tuple.sort w 6)
  · exact Or.inl ⟨upper.le,shrink vm,full⟩
  refine Or.inr ⟨⟨⟨⟨cod,model,lower,upper,shrink rm,four,five,frame⟩,allFrames⟩,noPencil⟩,?_⟩
  intro G w fr light heavy
  have inv := le_of_not_gt fun bad ↦ full ⟨G,w,fr,light,heavy,bad⟩
  have ord : w (Tuple.sort w 6)≤w (Tuple.sort w 7) := Tuple.monotone_sort w (by decide : (6:Fin 9)≤7)
  have big : 50/19<(∑ i : Fin 7,w (Tuple.sort w (i.castAdd 2))) := lt_of_not_ge fun bad ↦
    small ⟨G,w,fr,by linarith only [ord,heavy],bad⟩
  obtain ⟨L,sur,values,weights,_,_⟩ := fr
  have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
  have g := surjectiveQuotient_geoForm L sur geo values
  obtain ⟨excludeA,excludeB⟩ := elevenThreeHeavy_forbiddenCosts g ((singularCodim_surjectiveQuotient_of_pullback L sur eq 3).mp cod) weights light inv big
  exact ⟨inv,big,elevenThreeHeavy_quadraticSpan g.1 weights (Tuple.sort w) (Tuple.monotone_sort w) excludeA excludeB⟩

end DimensionGrowth
