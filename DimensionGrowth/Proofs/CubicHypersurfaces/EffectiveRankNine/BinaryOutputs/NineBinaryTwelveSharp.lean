/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryLargeRectangle
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryTwelveReduction
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.LinearQuotientCount
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightLinear
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBaseWeights
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes

/-! Sharp original projective counting in the complete binary alternative
with twelve ambient coordinates and nine effective variables. Balanced
representatives preserve the projective height of the two light coordinates. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A large slope in the original projective count has the same light height
in the balanced integral box. The three-dimensional original kernel costs a
constant, uniformly in its Plücker height. -/
theorem nineBinary_originalLargeSlopes (pub : Claim.publishedCounting) (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (A : ℝ) (unit : 1≤A) :
    ∃ C>(0:ℝ),∀ (F : Poly K 12) (G : Poly K 9) (L : Vec K 12 →ₗ[K] Vec K 9) (w : Vec ℝ 9),
      F.IsHomogeneous 3 → Function.Surjective L → (∀ x,eval x F=eval (L x) G) →
      G.IsHomogeneous 3 → effective G=9 → normalWeights G w → nineBinaryHeavyPartials G (Tuple.sort w) →
      w (Tuple.sort w 0)+2*w (Tuple.sort w 4)≤1 → 18/19<w (Tuple.sort w 6) →
      (∀ R≥(1:ℝ),L '' integralBox K 12 R⊆rectBox (fun i ↦ A*R*(A*coeffHeight F)^(w i))) →
      ∀ B≥(1:ℝ),coeffHeight F≤B^(19/25:ℝ) → shortFree F B →
      CardBound {q∈atHeight (hypersurface F) B | 2*B^(1/8:ℝ)<Height.mulHeight (nineBinaryLight (Tuple.sort w) (L q.rep))}
        (C*B^10) := by
  classical
  obtain ⟨c,_,balanced⟩ := balancedRepresentative K
  let M := max 1 c
  have hM : 1≤M := le_max_left ..
  let D := A*M*A
  have hD := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le unit hM) unit
  have mp := zero_lt_one.trans_le hM
  have ap := zero_lt_one.trans_le unit
  obtain ⟨b,hb,fibres⟩ := longVertexFibreBounds lattice K 12
  obtain ⟨k,pk,count⟩ := nineBinary_rectangularLargeSlopes pub K D hD
  have pb := zero_lt_one.trans_le hb
  refine ⟨k*(b*M^3),by positivity,?_⟩
  intro F G L w fh onto values hom rank weights binary first large image B big low free
  have bp := zero_lt_one.trans_le big
  have scale := one_le_mul_of_one_le_of_one_le hM big
  let T (i : Fin 9) := A*(M*B)*(A*coeffHeight F)^(w i)
  have height : 0≤coeffHeight F := (Height.mulHeight_pos _).le
  have widths (i : Fin 9) : T i≤D*B^(1+19/25*w i) := by
    have aa : A^(w i)≤A := (Real.rpow_le_rpow_of_exponent_le unit (weights.1 i).2).trans_eq (Real.rpow_one A)
    have ff := Real.rpow_le_rpow height low (weights.1 i).1
    have product := mul_le_mul aa ff (Real.rpow_nonneg height _) ap.le
    calc
      _ = A*(M*B)*(A^(w i)*(coeffHeight F)^(w i)) := by dsimp only [T]; rw [Real.mul_rpow ap.le height]
      _ ≤ A*(M*B)*(A*(B^(19/25:ℝ))^(w i)) := mul_le_mul_of_nonneg_left product (by positivity)
      _ = _ := by rw [← Real.rpow_mul bp.le,Real.rpow_add bp,Real.rpow_one]; dsimp only [D]; ring
  have bound := count G w T B hom rank weights binary first large big widths
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have rk : finrank K L.ker=3 := by omega
  have long := quotientKernel_firstMinimum_of_shortFree L values (by omega) (A:=1) (B:=B) (by simpa using free) le_rfl bp.le
  let P := (nineBinaryLight (Tuple.sort w)).comp L
  let S := {x∈integralBox K 12 (M*B) | eval x F=0 ∧ 2*B^(1/8:ℝ)<Height.mulHeight (P x)}
  have raw := linearImageBox_by_fibres L onto (S:=S)
    (I:={y∈rectBox T | eval y G=0 ∧ 2*B^(1/8:ℝ)<Height.mulHeight (nineBinaryLight (Tuple.sort w) y)}) (fun _ hx ↦ hx.1)
    (fun x hx ↦ ⟨image (M*B) scale ⟨x,hx.1,rfl⟩,(values x).symm.trans hx.2.1,hx.2.2⟩) bound
    (by positivity : 0≤b*M^3) (fun z ↦ by simpa using fibres _ 0 3 (by simpa using rk) z M B hM big long)
  choose a nz side using balanced 12
  let z (p : Point K 12) := a p • p.rep
  have nzZ (p) : z p≠0 := smul_ne_zero (nz p) p.rep_ne_zero
  have project (p) : Projectivization.mk K (z p) (nzZ p)=p :=
    ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a p,rfl⟩).trans p.mk_rep
  have inj : Function.Injective z := by
    intro p q eq
    rw [← project p,← project q]
    congr 1
  let V := {q∈atHeight (hypersurface F) B | 2*B^(1/8:ℝ)<Height.mulHeight (P q.rep)}
  have maps : Set.MapsTo z V S := by
    rintro p ⟨⟨on,ht⟩,lg⟩
    refine ⟨⟨(side p).1,fun i v ↦ ((side p).2 i v).trans (mul_le_mul (le_max_right ..) ht p.mulHeight_pos.le mp.le)⟩,?_,?_⟩
    · change eval (a p • p.rep) F=0
      rw [fh.eval_smul,show eval p.rep F=0 from on,mul_zero]
    · change 2*B^(1/8:ℝ)<Height.mulHeight (P (a p • p.rep))
      rwa [map_smul,Height.mulHeight_smul_eq_mulHeight _ (nz p)]
  refine ⟨(atHeight_finite _ _).subset (fun p (h : p∈V) ↦ h.1),
    (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn z maps inj.injOn raw.1)).trans (raw.2.trans_eq ?_)⟩
  ring

/-- All slopes of the complete binary heavy quotient at twelve original
coordinates satisfy the sharp uniform projective bound. -/
theorem nineBinary_twelveSharp (pub : Claim.publishedCounting) (quad : Claim.quadrics) (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (A : ℝ) (unit : 1≤A) :
    sharp K 12 (fun F B ↦ singularCodim F 3 ∧ effective F=9 ∧ coeffHeight F≤B^(19/25:ℝ) ∧
      shortFree F B ∧ nineBinaryTwelveFrame F A) := by
  obtain ⟨c,pc,small⟩ := nineBinary_originalAllSmallSlopes pub quad K
  obtain ⟨d,pd,tall⟩ := nineBinary_originalLargeSlopes pub lattice K A unit
  refine ⟨c+d,add_pos pc pd,?_⟩
  rintro F geo B big ⟨cod,eff,low,free,G,w,p,⟨L,onto,values,weights,_,image⟩,_,_,_,_,_,first,_,large,binary⟩
  have g := surjectiveQuotient_geoForm L onto geo values
  have rank : effective G=9 := (surjectiveQuotient_effective L onto values).symm.trans eff
  let σ := Tuple.sort w
  let u := w ∘ σ
  have order : Monotone u := Tuple.monotone_sort w
  have high (i : Fin 3) : 1/2<w (σ (Fin.natAdd 6 i)) := by
    have le := order (show (6:Fin 9)≤Fin.natAdd 6 i by change 6≤6+i.val; omega)
    change 18/19<u 6 at large
    change 1/2<u (Fin.natAdd 6 i)
    linarith
  have one : 1≤B := by linarith
  have lo := small F G L w σ geo cod onto values g.1 rank weights high binary B big
  have hi := tall F G L w geo.1 onto values g.1 rank weights binary first large image B one low free
  have all := lo.union hi
  rw [← add_mul] at all
  have full : CardBound (atHeight (hypersurface F) B) ((c+d)*B^10) := all.subset (fun q hq ↦ by
    by_cases short : Height.mulHeight (nineBinaryLight σ (L q.rep))≤2*B^(1/8:ℝ)
    · exact Or.inl ⟨hq,short⟩
    · exact Or.inr ⟨hq,lt_of_not_ge short⟩)
  simpa only [Nat.cast_ofNat,show (12:ℝ)-2=10 by norm_num,add_zero,Real.rpow_ofNat] using full

/-- The positive-output counts in ten and eleven original coordinates complete the
quadric-span estimate in effective rank nine under the stated hypotheses. -/
theorem nineVariableQuadricSpan_of_tenEleven (pub : Claim.publishedCounting) (quad : Claim.quadrics)
    (lattice : Claim.latticeMinima) (seven : Claim.cubicSevenfolds) (ind : Claim.fixedFamilyInduction)
    (strong : Claim.strongCoefficientCutoff) (flags : Claim.descendedQuadricFlag)
    (sectionBound : Claim.invariantVertexSmallHeight) (det : Claim.hessianFlagHeight)
    (boxes : Claim.boxesAndGrid) (linear : Claim.maximalLinearComponent)
    (lower : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10≤n → n≤11 →
      ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ nineRemainingPositiveFlag F ∧ effective F=9 ∧
        coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B))) : Claim.nineVariableQuadricSpan := by
  apply nineVariableQuadricSpan_of_binaryTwelve pub quad lattice seven ind strong flags sectionBound det boxes linear lower
  intro K _ _ A unit
  refine ⟨1,le_rfl,?_⟩
  have sharpBound := (nineBinary_twelveSharp pub quad lattice K A unit.le).withEpsilon
  intro η pos
  obtain ⟨c,pc,count⟩ := sharpBound η pos
  refine ⟨c,pc,?_⟩
  rintro F g B big ⟨flag,eff,low,free,_,_,frame⟩
  exact count F g B big ⟨flag.1,eff,low,by simpa using free,frame⟩

end DimensionGrowth
