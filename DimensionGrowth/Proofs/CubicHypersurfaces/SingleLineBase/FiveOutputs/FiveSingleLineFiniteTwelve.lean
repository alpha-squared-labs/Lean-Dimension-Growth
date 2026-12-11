/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteKernelHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneMiddle
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryTwelveSharp
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryTwelveReduction
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.Quadrics
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.VariableDegreeSurfaceCut
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid

/-! Twelve original coordinates in the generically finite five-output
case. The binary and ternary quotient estimates dispose of every frame
except those giving a small original singular space of codimension four. -/

public noncomputable section
open Module
namespace DimensionGrowth

private theorem weightedKernel_or_countedFrame {K : Type} [Field K] [NumberField K] {F : Poly K 12} {A D : ℝ}
    (geo : geoForm 3 F) (eff : effective F=9) (heavy : nineHeavyQuotientFrame F A)
    (kernel : ∀ {G : Poly K 9} {w : Vec ℝ 9}, quotientFrame F A G w → ∀ p, (∀ j,w j≤w p) →
      75/19<∑ i ∈ Finset.univ.erase p,w i → 1<w (Tuple.sort w 0)+2*w (Tuple.sort w 4) →
      ∃ S : Submodule K (Vec K 12),finrank K S+4=12 ∧ (S:Set _)⊆singularCone F ∧
        planeHeight S≤D*(coeffHeight F)^(23/19:ℝ)) :
    (∃ S : Submodule K (Vec K 12),finrank K S+4=12 ∧ (S:Set _)⊆singularCone F ∧
      planeHeight S≤D*(coeffHeight F)^(23/19:ℝ)) ∨ nineBinaryTwelveFrame F A ∨ nineTernaryArithmeticFrame F A := by
  obtain ⟨G,w,p,frame,largest,_,degree,expensive⟩ := heavy
  by_cases crit : 1<w (Tuple.sort w 0)+2*w (Tuple.sort w 4)
  · exact Or.inl (kernel frame p largest (expensive p degree) crit)
  obtain ⟨L,onto,values,weights,vertex,box⟩ := frame
  have g := surjectiveQuotient_geoForm L onto geo values
  have r := (surjectiveQuotient_effective L onto values).symm.trans eff
  obtain ⟨large,ranks⟩ := nineHeavyWeights_hessianRanks g r weights p largest (expensive p degree)
  apply Or.inr
  apply splitFrame
  exact ⟨G,w,p,⟨L,onto,values,weights,vertex,box⟩,largest,large,degree,expensive,fun x ↦ (ranks x).2,
    le_of_not_gt crit,nineHeavy_partialBlocks g.1 r weights p largest (expensive p degree) (le_of_not_gt crit)⟩

/-- For five outputs in twelve original variables it suffices to count
forms with an original ground-field singular eight-space of relative
Plücker height `O(H(F)^(23/19))`. Here `D` and the short-vector dilation
are independent of the coefficients. -/
theorem fiveSingleLineFinite_twelve_iff_smallSingularSpaces (K : Type) [Field K] [NumberField K]
    (P : Poly K 12 → Prop) (full : ∀ {F},geoForm 3 F → P F → effective F=9) :
    fiveSingleLineMiddleCount K 12 P 4 ↔ ∀ D≥(1:ℝ), fiveSingleLineMiddleCount K 12
      (fun F ↦ P F ∧ ∃ S : Submodule K (Vec K 12),finrank K S+4=12 ∧ (S:Set _)⊆singularCone F ∧
        planeHeight S≤D*(coeffHeight F)^(23/19:ℝ)) 4 := by
  constructor
  · rintro ⟨M,hM,count⟩ D _
    exact ⟨M,hM,count.monoFamily fun _ _ _ h ↦ ⟨h.1,h.2.1.1,h.2.2⟩⟩
  intro residual
  let T : Family K 12 := fun F B ↦ singularCodim F 3 ∧ P F ∧
    B^(((12-9:ℕ):ℝ)/4)<coeffHeight F ∧ coeffHeight F<B^(19/25:ℝ)
  obtain ⟨M,hM,count⟩ := nineVariable_twelve_of_heavyFrames boxesAndGrid_proved K T (by
    intro A ha
    obtain ⟨D,hD,kernel⟩ := fiveSingleLineFinite_weightedKernelHeight K 12 A ha.le
    obtain ⟨M,hm,small⟩ := residual D hD
    have binary := (nineBinary_twelveSharp publishedCounting_proved quadrics latticeMinima K A ha.le).withEpsilon
    have ternary := (nineTernary_twelveSharp publishedCounting_proved quadrics boxesAndGrid_proved latticeMinima K A ha.le).withEpsilon
    refine ⟨M,hm,fun ε ep ↦ ?_⟩
    obtain ⟨C,cp,estimate⟩ := (small.union (binary.union ternary)) ε ep
    refine ⟨C,cp,?_⟩
    rintro F geo B two ⟨⟨cod,model,lower,upper⟩,eff,cap,free,heavy⟩
    have basic : shortFree F B := fun x hx ↦ free x ⟨hx.1,hx.2.1,fun i v ↦
      (hx.2.2 i v).trans (le_mul_of_one_le_left (by linarith) hm)⟩
    apply estimate F geo B two
    rcases weightedKernel_or_countedFrame geo eff heavy (kernel geo eff) with S|bin|tern
    · exact Or.inl ⟨cod,⟨model,S⟩,lower,upper,free⟩
    · exact Or.inr (Or.inl ⟨cod,eff,cap,basic,bin⟩)
    · exact Or.inr (Or.inr ⟨cap,basic,tern⟩))
  exact ⟨M,hM,count.monoFamily fun _ _ geo h ↦
    ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,full geo h.2.1,h.2.2.2.1.le,h.2.2.2.2⟩⟩

end DimensionGrowth
