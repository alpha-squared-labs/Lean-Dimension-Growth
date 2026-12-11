/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenTwoHeavy
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenTernaryCount
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineElevenThreeWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicFreeLinearFibres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import Mathlib.Algebra.MvPolynomial.Funext

/-! The last two and three heavy directions in ten original coordinates.
On the three-direction branch the six-row kernel counts invariant sections.
Outside those sections and the four-monomial model, its seven-row subspace
has height O(H(F)^(50/19)) and counts the interval through B^(19/50). -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem tenThreeHeavy_count (K : Type) [Field K] [NumberField K] (A : ℝ) (au : 1≤A) :
    ∃ M≥(1:ℝ), withEpsilon K 10 (fun F B ↦ singularCodim F 3 ∧ effective F=9 ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ∃ (G : Poly K 9) (w : Vec ℝ 9), quotientFrame F A G w ∧
        let σ := Tuple.sort w
        let u := w ∘ σ
        u 0+2*u 5≤1 ∧ 1<u 0+2*u 6 ∧
        (1<2*u 1+u 6 ∨ (coeffHeight F≤B^(19/50:ℝ) ∧
          (∑ i : Fin 7,u (i.castAdd 2))≤50/19))) := by
  obtain ⟨D,du,six⟩ := sortedRows_ker_price K 10 9 6 (by decide) A (5/2) au (by norm_num)
  obtain ⟨E,eu,seven⟩ := sortedRows_ker_price K 10 9 7 (by decide) A (50/19) au (by norm_num)
  obtain ⟨N,nu,sections⟩ := linearSection_pair_shortFree K 10 (by decide) D du
  obtain ⟨R,_,spaces⟩ := fiveSingleLineTen_smallThreeSpace K E eu
  refine ⟨max N R,nu.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := (sections.union spaces) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨cod,eff,upper,free,G,w,frame,light,heavy,cases⟩
  obtain ⟨L,sur,values,weights,_,box⟩ := frame
  let σ := Tuple.sort w
  let u := w ∘ σ
  have bo : 1≤B := by linarith
  have shrink {r : ℝ} (small : r≤max N R) : shortFree F (r*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right small (by linarith))⟩
  have budget {a b d : ℝ} (height : coeffHeight F≤B^a) (pos : 0≤b) (fits : a*b≤d) :
      (coeffHeight F)^b≤B^d :=
    (Real.rpow_le_rpow (Height.mulHeight_pos _).le height pos).trans
      (((Real.rpow_mul (zero_le_one.trans bo) ..).symm).le.trans (Real.rpow_le_rpow_of_exponent_le bo fits))
  apply count F geo B two
  rcases cases with invariant | ⟨height,cost⟩
  · let S := (sortedRows L w 6 (by decide)).ker
    obtain ⟨dim,price⟩ := six F L w sur box (elevenThreeHeavy_prefixCost (weights.1 _).1 light)
    have d : finrank K S=4 := by change finrank K S+6=10 at dim; omega
    have sing := nineVariable_sortedRows_singular (m:=6) (by decide) L sur geo values weights heavy
    exact Or.inl ⟨⟨_,S,sortedRows_invariantSection (s:=7) (m:=6) (by decide) (by decide)
      F G w L sur geo values weights invariant,
      fun x v z hv hz ↦ singularSubspace_secondDifference geo.1 sing x v z hv hz,
      by omega,price.trans (mul_le_mul_of_nonneg_left (budget upper (by norm_num) (by rw [d]; norm_num))
        (zero_le_one.trans du))⟩,shrink (le_max_left ..)⟩
  · let S := (sortedRows L w 7 (by decide)).ker
    obtain ⟨dim,price⟩ := seven F L w sur box cost
    have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
    have vertex := surjectiveQuotient_vertex_of_effective L sur G eq eff
    have inside : kernelSpace F≤S := by
      rw [kernelSpace,vertex,Submodule.span_eq]
      intro x hx
      funext i
      change L x _=0
      rw [LinearMap.mem_ker.mp hx]
      rfl
    have ord : u 6≤u 7 := Tuple.monotone_sort w (by decide : (6:Fin 9)≤7)
    have nextHeavy : 1<u 0+2*u 7 := by change 1<u 0+2*u 6 at heavy; linarith
    have cap := (budget height (by norm_num) (by norm_num : (19/50:ℝ)*(50/19)≤1)).trans_eq (Real.rpow_one B)
    exact Or.inr ⟨cod,eff,upper.trans ((Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (19/25:ℝ)≤1)).trans_eq
      (Real.rpow_one B)),shrink (le_max_right ..),S,by change finrank K S+7=10 at dim; omega,inside,
      nineVariable_sortedRows_singular (m:=7) (by decide) L sur geo values weights nextHeavy,
      price.trans (mul_le_mul_of_nonneg_left cap (zero_le_one.trans eu))⟩

/-- The weight conditions required of every arithmetic frame of a remaining ten-coordinate cubic. -/
@[expose] def tenHeavyWeightObstruction {K : Type} [Field K] [NumberField K]
    (F : Poly K 10) (B : ℝ) (w : Vec ℝ 9) : Prop :=
  let u := w ∘ Tuple.sort w
  let s := ∑ i : Fin 7,u (i.castAdd 2)
  (1<u 0+2*u 6 → 2*u 1+u 6≤1 ∧ s≤50/19 ∧ B^(19/50:ℝ)<coeffHeight F) ∧
    (u 0+2*u 6≤1 → 1<u 0+2*u 7 →
      2*u 1+u 3≤1 ∧ 25/19<s ∧ B^(8/21:ℝ)<coeffHeight F)

@[expose] def fiveSingleLineTenWeightRemaining (K : Type) [Field K] [NumberField K]
    (A D M : ℝ) : Family K 10 := fun F B ↦ fiveSingleLineTenOutsideTernary K A D M F B ∧
      ∀ (G : Poly K 9) (w : Vec ℝ 9),quotientFrame F A G w → tenHeavyWeightObstruction F B w

theorem fiveSingleLineFinite_ten_iff_weightRemaining (K : Type) [Field K] [NumberField K] :
    fiveSingleLineMiddleCount K 10 (singleLineRankOneModel 5) 4 ↔
      ∀ A≥(1:ℝ),∀ D≥(1:ℝ),∃ M≥(1:ℝ),withEpsilon K 10 (fiveSingleLineTenWeightRemaining K A D M) := by
  rw [fiveSingleLineFinite_ten_iff_outsideTernary]
  constructor
  · intro all A au D du
    obtain ⟨M,mu,count⟩ := all A au D du
    exact ⟨M,mu,count.monoFamily fun _ _ _ h ↦ h.1⟩
  intro all A au D du
  obtain ⟨T,tu,twoHeavy⟩ := fiveSingleLineTen_twoHeavyCutoff K A au
  obtain ⟨P,_,threeHeavy⟩ := tenThreeHeavy_count K A au
  obtain ⟨R,_,rest⟩ := all A au D du
  let M := max T (max P R)
  refine ⟨M,tu.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := (twoHeavy.union (threeHeavy.union rest)) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨⟨⟨⟨cod,model,lower,upper,free,four⟩,five,cuts,frames⟩,mixed⟩,ternary⟩
  have shrink {r : ℝ} (small : r≤M) : shortFree F (r*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right small (by linarith))⟩
  obtain ⟨Q,forms,_,gen,_,_⟩ := (show singleLineRankOneModel 5 F from model)
  have eff := genericallyFiniteNormal_effective geo.1 Q forms gen
  apply count F geo B two
  by_cases obstruction : ∀ (G : Poly K 9) (w : Vec ℝ 9),quotientFrame F A G w → tenHeavyWeightObstruction F B w
  · exact Or.inr (Or.inr ⟨⟨⟨⟨⟨cod,model,lower,upper,shrink ((le_max_right ..).trans (le_max_right ..)),four⟩,
      five,cuts,frames⟩,mixed⟩,ternary⟩,obstruction⟩)
  push Not at obstruction
  obtain ⟨G,w,fr,fails⟩ := obstruction
  let σ := Tuple.sort w
  let u := w ∘ σ
  let s := ∑ i : Fin 7,u (i.castAdd 2)
  have light := frames G w fr
  by_cases heavy : 1<u 0+2*u 6
  · right; left
    refine ⟨cod,eff,upper.le,shrink ((le_max_left ..).trans (le_max_right ..)),G,w,fr,light,heavy,?_⟩
    by_cases invariant : 1<2*u 1+u 6
    · exact Or.inl invariant
    have price : s≤50/19 := by
      by_contra! expensive
      obtain ⟨L,sur,values,weights,_,_⟩ := fr
      have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
      have gg := surjectiveQuotient_geoForm L sur geo values
      have cg := (singularCodim_surjectiveQuotient_of_pullback L sur eq 3).mp cod
      obtain ⟨h,c⟩ := elevenThreeHeavy_forbiddenCosts gg cg weights light (le_of_not_gt invariant) expensive
      exact ternary G w ⟨L,sur,values,weights,by assumption,by assumption⟩ light heavy
        (elevenThreeHeavy_quadraticSpan gg.1 weights σ (Tuple.monotone_sort w) h c)
    exact Or.inr ⟨le_of_not_gt fun high ↦ fails ⟨fun _ ↦ ⟨le_of_not_gt invariant,price,high⟩,
      fun low ↦ (heavy.not_ge low).elim⟩,price⟩
  left
  have first := le_of_not_gt heavy
  have nextHeavy : 1<u 0+2*u 7 := by
    by_contra! lightSeven
    exact fails ⟨fun h ↦ (heavy h).elim,fun _ h ↦ (h.not_ge lightSeven).elim⟩
  refine ⟨cod,eff,upper.le,shrink (le_max_left ..),G,w,fr,first,nextHeavy,?_⟩
  by_contra! none
  exact fails ⟨fun h ↦ (heavy h).elim,fun _ _ ↦ ⟨none.2.2,none.2.1,none.1⟩⟩

end DimensionGrowth
