/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFourHeavyMiddle
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightTwoHeavySection
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightTwoHeavyPartials
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibility
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightLinear
import Mathlib.Algebra.MvPolynomial.Funext

/-! The two widest directions are jointly linear. The part where their
polars have the lightest row as common factor admits two short directions
in the original lattice. In the remaining case with exactly two heavy
directions, a ground-field combination of the polars still has this factor. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth

@[expose] def singleLineFourTwoHeavyRemaining (K : Type) [Field K] [NumberField K] (J A D M : ℝ) : Family K 10 :=
  fun F B ↦ singleLineRankOneModel 4 F ∧ B^(2/3:ℝ)<coeffHeight F ∧ coeffHeight F<B^(19/25:ℝ) ∧
    shortFree F (M*B) ∧ largeNormSubspaces 8 F B J ∧ ¬smallSingularFourSpace F (D*B) ∧
    ∃ (G : Poly K 8) (w : Vec ℝ 8), quotientFrame F A G w ∧ let σ := Tuple.sort w; let u := w ∘ σ
    u 0+2*u 4≤1 ∧ 2*u 1+u 5≤1 ∧ 1/2<u 6 ∧ 50/19<∑ i : Fin 6,u (Fin.natAdd 2 i) ∧
    2*u 1+u 6≤1 ∧ 50/19<∑ i ∈ Finset.univ.erase (σ 7),w i ∧
    (u 5≤1/2 → ∃ a b : K,(a≠0 ∨ b≠0) ∧ X (σ 0) ∣ C a*pderiv (σ 6) G+C b*pderiv (σ 7) G)

theorem singleLineFourTen_iff_twoHeavyMiddle (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] (J : ℝ) (hJ : 1≤J) : singleLineFourTenCount K ↔
    ∀ A ≥ (1:ℝ),∀ D ≥ (1:ℝ),∃ M≥(1:ℝ),withEpsilon K 10 (singleLineFourTwoHeavyRemaining K J A D M) := by
  rw [singleLineFourTen_iff_nonheavyMiddle seven K J hJ]
  constructor
  · intro done A ao D du
    obtain ⟨M,mu,points⟩ := done A ao D du
    refine ⟨M,mu,points.monoFamily ?_⟩
    rintro F B _ ⟨model,lo,hi,free,norm,space,G,w,frame,four,five,heavy,large,_⟩
    exact ⟨model,lo,hi,free,norm,space,G,w,frame,four,five,heavy,large⟩
  intro next A ao D du
  obtain ⟨M,mu,rest⟩ := next A ao D du
  obtain ⟨T,_,invariant⟩ := eightWeight_twoHeavyInvariant K ao
  have linear := eightWeight_linearCoordinate boxesAndGrid_proved latticeMinima resultantCount K 10
    (by decide) ao (by norm_num : 0≤(50/19:ℝ)) (by norm_num)
  let U := max M (max T A)
  refine ⟨U,mu.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨c,cp,count⟩ := (invariant.union (linear.union rest)) ε ep
  refine ⟨c,cp,?_⟩
  rintro F geo B two ⟨model,lo,hi,free,norm,space,G,w,frame,four,five,heavy,large⟩
  have shrink {a : ℝ} (le : a≤U) : shortFree F (a*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
  apply count F geo B two
  let σ := Tuple.sort w
  let u := w ∘ σ
  by_cases common : 1<2*u 1+u 6
  · exact Or.inl ⟨hi.le,shrink ((le_max_left T A).trans (le_max_right ..)),G,w,frame,four,five,heavy,common⟩
  right
  have ⟨L,sur,values,weights,_,_⟩ := frame
  have ⟨Q,qmodel,line,gen,small,_⟩ := model
  have shape : singleLineFiniteModel 4 F := ⟨Q,qmodel,line,gen,small⟩
  have rk := (surjectiveQuotient_effective L sur values).symm.trans (genericallyFiniteNormal_effective geo.1 Q qmodel gen)
  by_cases afford : (∑ i ∈ Finset.univ.erase (σ 7),w i)≤50/19
  · have last : 1/2<u 7 := lt_of_lt_of_le heavy (Tuple.monotone_sort w (show (6:Fin 8)≤7 by decide))
    exact Or.inl ⟨hi.le,shrink ((le_max_right T A).trans (le_max_right ..)),G,w,σ 7,frame,
      le_antisymm (heavyWeight_degreeOf_le_one weights last) (effective_degreeOf_pos rk _),afford⟩
  refine Or.inr ⟨model,lo,hi,shrink (le_max_left ..),norm,space,G,w,frame,
    four,five,heavy,large,le_of_not_gt common,lt_of_not_ge afford,?_⟩
  have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
  have cod := (singularCodim_surjectiveQuotient_of_pullback L sur eq 3).mp (singleLineSmallFibres_singularCodim (f:=4) shape)
  intro light
  exact eightWeight_twoHeavyCommonDirection (surjectiveQuotient_geoForm L sur geo values) cod weights four five light
    (lt_of_not_ge afford)

end DimensionGrowth
