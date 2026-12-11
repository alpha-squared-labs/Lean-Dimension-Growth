/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.TernaryOutputs.NineTernaryTwelve
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineStructuredHeavyReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryExceptionalSlopes
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldReduction

/-! After the ternary point count, the only remaining twelve-coordinate
heavy quotient is the complete binary system in the three largest partials.
The ten- and eleven-coordinate inputs are kept explicit. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

/-- The residual binary alternative, in its own original arithmetic frame. -/
def nineBinaryTwelveFrame {K : Type} [Field K] [NumberField K] (F : Poly K 12) (A : ℝ) : Prop :=
  ∃ (G : Poly K 9) (w : Vec ℝ 9) (p : Fin 9), quotientFrame F A G w ∧
    (∀ i,w i≤w p) ∧ 149/228<w p ∧ G.degreeOf p=1 ∧
    (∀ j,G.degreeOf j=1 → 75/19<∑ i ∈ Finset.univ.erase j,w i) ∧
    (∀ x : Vec (Alg K) 9,supportedAtWeight w (1/76) x → (hessian (geometric G) x).rank≤7) ∧
    let σ := Tuple.sort w
    let u := w ∘ σ
    u 0+2*u 4≤1 ∧ 17/38<u 3 ∧ 18/19<u 6 ∧ nineBinaryHeavyPartials G σ

private theorem splitFrame {K : Type} [Field K] [NumberField K] {F : Poly K 12} {A : ℝ}
    (frame : nineStructuredHeavyFrame F A) : nineBinaryTwelveFrame F A ∨ nineTernaryArithmeticFrame F A := by
  obtain ⟨G,w,p,shape,maxi,wp,dp,dj,rk,first,mid,large,branches⟩ := frame
  rcases branches with binary|⟨light,heavy,ternary⟩
  · exact Or.inl ⟨G,w,p,shape,maxi,wp,dp,dj,rk,first,mid,large,binary⟩
  let σ := Tuple.sort w
  let u := w ∘ σ
  have order : Monotone u := Tuple.monotone_sort w
  have weights : normalWeights G w := by
    obtain ⟨_,_,_,weights,_,_⟩ := shape
    exact weights
  have zero := (weights.1 (σ 0)).1
  have four : u 4≤1/2 := by change u 0+2*u 4≤1 at first; change 0≤u 0 at zero; linarith
  refine Or.inr ⟨G,w,σ,shape,fun i ↦ (order ?_).trans light.le,fun i ↦ (order ?_).trans four,fun i ↦ ?_,ternary⟩
  · change i.val≤2
    omega
  · change 3+i.val≤4
    omega
  · have ge := order (show (5:Fin 9)≤Fin.natAdd 5 i by change 5≤5+i.val; omega)
    change 17/19<u 5 at heavy
    change 1/2<u (Fin.natAdd 5 i)
    linarith

/-- The effective-rank-nine quadric-span bound follows from the positive-output bounds in ten
and eleven original coordinates and the count for the twelve-coordinate binary system. -/
theorem nineVariableQuadricSpan_of_binaryTwelve (pub : Claim.publishedCounting) (quad : Claim.quadrics)
    (lattice : Claim.latticeMinima) (seven : Claim.cubicSevenfolds) (ind : Claim.fixedFamilyInduction)
    (strong : Claim.strongCoefficientCutoff) (flags : Claim.descendedQuadricFlag)
    (sectionBound : Claim.invariantVertexSmallHeight) (det : Claim.hessianFlagHeight)
    (boxes : Claim.boxesAndGrid) (linear : Claim.maximalLinearComponent)
    (lower : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n → n ≤ 11 →
      ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ nineRemainingPositiveFlag F ∧ effective F=9 ∧
        coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B)))
    (binary : ∀ (K : Type) [Field K] [NumberField K] (A : ℝ), 1<A →
      ∃ M ≥ (1:ℝ), withEpsilon K 12 (fun F B ↦ nineRemainingPositiveFlag F ∧ effective F=9 ∧
        coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B) ∧ ¬spanCase F 4 ∧
        (∀ x : Vec (Alg K) 12,(hessian (geometric F) x).rank≤8) ∧ nineBinaryTwelveFrame F A)) :
    Claim.nineVariableQuadricSpan := by
  apply nineVariableQuadricSpan_of_structuredHeavyTwelve seven ind strong flags sectionBound det boxes linear lower
  intro K _ _ A unit
  obtain ⟨M,hM,count⟩ := binary K A unit
  have ternary := (nineTernary_twelveSharp pub quad boxes lattice K A unit.le).withEpsilon
  refine ⟨M,hM,?_⟩
  intro ε pos
  obtain ⟨c,pc,both⟩ := (count.union ternary) ε pos
  refine ⟨c,pc,?_⟩
  rintro F geo B big ⟨flag,eff,low,free,nonlinear,rk,shape⟩
  apply both F geo B big
  obtain binary|third := splitFrame shape
  · exact Or.inl ⟨flag,eff,low,free,nonlinear,rk,binary⟩
  · have basic : shortFree F B := fun x hx ↦ free x ⟨hx.1,hx.2.1,fun i v ↦
      (hx.2.2 i v).trans (le_mul_of_one_le_left (by linarith) hM)⟩
    exact Or.inr ⟨low,basic,third⟩

end DimensionGrowth
