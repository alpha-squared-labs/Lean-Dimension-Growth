/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineElevenPolarWeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteElevenFourHeavy
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import Mathlib.Algebra.MvPolynomial.Funext

/-! The eleven-coordinate five-output remainder after removing the finite
low-rank nets, the regular pencils, and the eight-dimensional section vertices. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

@[expose] def elevenPolarObstruction {K : Type} [Field K] [NumberField K]
    (F : Poly K 11) (B E : ℝ) (w : Vec ℝ 9) : Prop :=
  let u := w ∘ Tuple.sort w
  2*u 1+u 3≤1 ∧
    (1<u 0+2*u 6 → ∃ S : Submodule K (Vec K 11),finrank K S=5 ∧ (S:Set _)⊆singularCone F ∧
      directionalRank F S=3 ∧ planeHeight S≤E*B^(3:ℝ) ∧ ¬finiteProjectiveLowPolars F S) ∧
    (u 0+2*u 6≤1 → 1<u 0+2*u 7 → ∃ S : Submodule K (Vec K 11),finrank K S=4 ∧
      (S:Set _)⊆singularCone F ∧
      directionalRank F S=2 ∧ planeHeight S≤E*B^(2:ℝ) ∧ ∀ h∈S,effective (polar F h)≤2)

@[expose] def fiveSingleLineElevenPolarRemaining (K : Type) [Field K] [NumberField K]
    (A D E M : ℝ) : Family K 11 := fun F B ↦ fiveSingleLineElevenRemaining K A D M F B ∧
      ∀ (G : Poly K 9) (w : Vec ℝ 9),quotientFrame F A G w → w (Tuple.sort w 0)+2*w
        (Tuple.sort w 5)≤1 →
        elevenPolarObstruction F B E w

/-- For every original number field the entire eleven-coordinate middle
estimate is equivalent to the residual nets with infinitely many low-rank
directions, pencils of uniformly small rank, and the one-direction range. -/
theorem fiveSingleLineFinite_eleven_iff_polarRemaining (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] :
    fiveSingleLineMiddleCount K 11 (singleLineRankOneModel 5) 4 ↔
      ∀ A≥(1:ℝ),∀ D≥(1:ℝ),∀ E≥(1:ℝ),∃ M≥(1:ℝ),withEpsilon K 11
        (fiveSingleLineElevenPolarRemaining K A D E M) := by
  rw [fiveSingleLineFinite_eleven_iff_threeHeavy seven K]
  constructor
  · intro all A ha D hd E _
    obtain ⟨M,mu,ct⟩ := all A ha D hd
    exact ⟨M,mu,ct.monoFamily fun _ _ _ h ↦ h.1⟩
  intro all A ha D hd
  obtain ⟨C,co,six⟩ := elevenWeight_singularRows K 6 (by decide) A 3 ha (by norm_num)
  obtain ⟨J,jo,pencil⟩ := elevenWeight_singularRows K 7 (by decide) A (21/8) ha (by norm_num)
  let E := max C J
  have ce : C≤E := le_max_left .. 
  have je : J≤E := le_max_right ..
  have eo := co.trans ce
  obtain ⟨V,vo,invar⟩ := elevenWeight_firstThree_invariantCount K A ha
  obtain ⟨N,no,netCount⟩ := finiteProjectiveLowPolars_projective K 11 6 (by decide) E eo
  obtain ⟨P,po,pencilCount⟩ := finiteLowPolarCuts_projective K 11 7 (by decide) E 4 eo (by norm_num)
  obtain ⟨R,ro,rest⟩ := all A ha D hd E eo
  let M := max V (max N (max P R))
  have vm : V≤M := le_max_left ..
  have nm : N≤M := (le_max_left ..).trans (le_max_right ..)
  have pm : P≤M := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have rm : R≤M := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨M,vo.trans vm,fun ε ep ↦ ?_⟩
  obtain ⟨T,tp,count⟩ := (invar.union (netCount.union (pencilCount.union rest))) ε ep
  refine ⟨T,tp,?_⟩
  rintro F geo B two ⟨cod,model,lower,upper,free,four,five,frame⟩
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have shrink {p : ℝ} (small : p≤M) : shortFree F (p*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right small bp.le)⟩
  apply count F geo B two
  by_cases big : ∃ (G : Poly K 9) (w : Vec ℝ 9),quotientFrame F A G w ∧ 1<2*w (Tuple.sort w 1)+w
    (Tuple.sort w 3)
  · exact Or.inl ⟨cod,upper.le,shrink vm,big⟩
  right
  by_cases chart : ∃ S : Submodule K (Vec K 11),finrank K S+6=11 ∧ (S:Set _)⊆singularCone F ∧
      planeHeight S≤E*B^((11:ℝ)-6-2) ∧ finiteProjectiveLowPolars F S
  · exact Or.inl ⟨shrink nm,chart⟩
  right
  by_cases cuts : ∃ S : Submodule K (Vec K 11),finrank K S+7=11 ∧ (S:Set _)⊆singularCone F ∧
      planeHeight S≤E*B^((11:ℝ)-7-2) ∧ finiteLowPolarCuts F S 4
  · exact Or.inl ⟨shrink pm,cuts⟩
  right
  refine ⟨⟨cod,model,lower,upper,shrink rm,four,five,frame⟩,?_⟩
  intro G w fr fourLight
  let u := w ∘ Tuple.sort w
  have inv : 2*u 1+u 3≤1 := le_of_not_gt fun heavy ↦ big ⟨G,w,fr,heavy⟩
  obtain ⟨L,sur,values,weights,vh,box⟩ := fr
  obtain ⟨N,form,_,gen,_,_⟩ := (show singleLineRankOneModel 5 F from model)
  have eff := genericallyFiniteNormal_effective geo.1 N form gen
  have budget {c a d : ℝ} (le : c≤E) (p : 0≤a) (exp : (19/25:ℝ)*a≤d) : c*(coeffHeight F)^a≤E*B^d :=
    by
    have hx := Real.rpow_le_rpow (Height.mulHeight_pos _).le upper.le p
    rw [←Real.rpow_mul bp.le] at hx
    exact mul_le_mul le (hx.trans (Real.rpow_le_rpow_of_exponent_le one exp))
      (Real.rpow_nonneg (Height.mulHeight_pos _).le _) (zero_le_one.trans eo)
  refine ⟨inv,?_,?_⟩
  · intro heavy
    have price : (∑ i : Fin 6,w (Tuple.sort w ⟨i.val,by omega⟩))≤3 := by
      have small : ∀ i : Fin 6,w (Tuple.sort w ⟨i.val,by omega⟩)≤1/2 := by
        intro i
        have ord : w (Tuple.sort w ⟨i.val,by omega⟩)≤u 5 := Tuple.monotone_sort w
          (show (⟨i.val,by omega⟩:Fin 9)≤5 by change i.val≤5;omega)
        change w (Tuple.sort w ⟨i.val,by omega⟩)≤w (Tuple.sort w 5) at ord
        linarith only [ord,fourLight,(weights.1 (Tuple.sort w 0)).1]
      exact (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ ↦ (1/2:ℝ)) fun i _ ↦ small i).trans_eq
        (by norm_num)
    obtain ⟨S,dim,sing,rk,ht⟩ := six geo eff ⟨L,sur,values,weights,vh,box⟩ heavy price
    have price := ht.trans (budget ce (by norm_num) (by norm_num : (19/25:ℝ)*3≤3))
    refine ⟨S,by omega,sing,by omega,price,fun good ↦ chart ⟨S,dim,sing,?_,good⟩⟩
    convert price using 2 <;> norm_num
  · intro twoDir heavy
    have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦
      (values x).trans (eval_linearPullback L x G).symm
    have g := surjectiveQuotient_geoForm L sur geo values
    have cheap := elevenWeight_sevenRowPrice g
      ((singularCodim_surjectiveQuotient_of_pullback L sur eq 3).mp cod) weights twoDir inv
    obtain ⟨S,dim,sing,rk,ht⟩ := pencil geo eff ⟨L,sur,values,weights,vh,box⟩ heavy cheap
    have price := ht.trans (budget je (by norm_num) (by norm_num : (19/25:ℝ)*(21/8)≤2))
    have r : directionalRank F S=2 := by omega
    refine ⟨S,by omega,sing,r,price,?_⟩
    intro h hh
    by_contra! high
    apply cuts
    refine ⟨S,dim,sing,?_,finiteLowPolarCuts_of_pencil geo.1 S r ⟨h,hh,high⟩⟩
    convert price using 2 <;> norm_num

end DimensionGrowth
