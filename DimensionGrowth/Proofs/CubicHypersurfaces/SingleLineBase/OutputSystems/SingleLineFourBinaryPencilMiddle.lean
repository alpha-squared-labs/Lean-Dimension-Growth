/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ThreeRowRankTwoRadical
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.LowPolarSingularSpaceCount
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagRankThree
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap

/-! All three transverse ranks are counted on the three-row side of the
two-heavy interval. On its other side the two heavy derivatives belong
to the binary quadratic pencil in the first two quotient coordinates. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A sufficiently small rational singular five-space containing the full
vertex gives the projective estimate for four-output single-line cubics. -/
theorem fourSingleLine_smallFiveSpace (K : Type) [Field K] [NumberField K] (D : ℝ) (du : 1≤D) :
    ∃ M≥(1:ℝ),withEpsilon K 10 (fun F B ↦ singleLineFiniteModel 4 F ∧ coeffHeight F≤B ∧ shortFree F (M*B) ∧
      ∃ S : Submodule K (Vec K 10),finrank K S=5 ∧ kernelSpace F≤S ∧ (S:Set _)⊆singularCone F ∧
        planeHeight S≤D*B^(3/2:ℝ)) := by
  obtain ⟨M,mu,regular⟩ := fourSingleLine_regularFiveSpace K D du
  obtain ⟨N,_,low⟩ := lowPolarSpace_projective K 10 5 (by decide) (by decide) D du
  refine ⟨max M N,mu.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := (regular.union low) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨model,height,free,S,dim,inside,sing,price⟩
  have bo : 1≤B := by linarith
  have shrink {a : ℝ} (le : a≤max M N) : shortFree F (a*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
  apply count F geo B two
  by_cases hit : ∃ h∈S,3≤effective (polar F h)
  · exact Or.inl ⟨model,height,shrink (le_max_left ..),S,dim,inside,sing,price,hit⟩
  have ⟨Q,form,_,finite,_⟩ := model
  have eff := genericallyFiniteNormal_effective geo.1 Q form finite
  have lowRank (v) (hv : v∈S) : (hessian F v).rank≤2 := by
    have bound : effective (polar F v)≤2 := by by_contra! large;exact hit ⟨v,hv,large⟩
    rw [←cubicHessianMap_apply geo.1]
    exact (quadricHessian_rank_effective (cubicPolar_homogeneous geo.1 v)).le.trans bound
  have power {a : ℝ} (le : 3/2≤a) := price.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le bo le) (zero_le_one.trans du))
  exact Or.inr ⟨singleLineSmallFibres_singularCodim (f:=4) model,height,shrink (le_max_right ..),S,dim,sing,
    (power (by norm_num : (3/2:ℝ)≤3)).trans_eq (by simp),power (by norm_num),lowRank,
    normalFlag_radical_rankTwo geo.1 S (by omega)⟩

/-- For either heavy coordinate only the three binary quadratic monomials
can occur when the zeroth and second rows already exceed its weight budget. -/
theorem eightWeight_twoHeavyBinary {k : Type} [Field k] [CharZero k] {G : Poly k 8} {w : Vec ℝ 8}
    (hom : G.IsHomogeneous 3) (weights : normalWeights G w) (cross : 1<w (Tuple.sort w 0)+w (Tuple.sort w 2)+w (Tuple.sort w 6)) :
    let σ := Tuple.sort w
    ∀ p : Fin 8,6≤p → ∀ a∈(pderiv (σ p) G).support,∃ i j : Fin 2,a=quadraticMonomialIndex (σ (i.castAdd 6)) (σ (j.castAdd 6)) := by
  intro σ p hp a ha
  let u := w ∘ σ
  have ord : Monotone u := Tuple.monotone_sort w
  obtain ⟨x,y,eq,cost⟩ := cubicPartial_weightedPair hom weights (σ p) a ha
  have back (i) : u (σ.symm i)=w i := congrArg w (σ.apply_symm_apply i)
  let i := σ.symm x
  let j := σ.symm y
  have budget : u i+u j+u p≤1 := by simpa only [i,j,back,u,Function.comp_apply] using cost
  have low (i j : Fin 8) (bound : u i+u j+u p≤1) : i.val<2 := by
    by_contra! hi
    change 1<u 0+u 2+u 6 at cross
    have pos : (2:Fin 8) ≤ i := hi
    linarith only [cross,bound,ord pos,ord (Fin.zero_le j),ord hp]
  refine ⟨⟨i.val,low i j budget⟩,⟨j.val,low j i (by linarith only [budget])⟩,?_⟩
  change a=quadraticMonomialIndex (σ i) (σ j)
  simpa only [i,j,Equiv.apply_symm_apply] using eq

@[expose] def singleLineFourBinaryPencilRemaining (K : Type) [Field K] [NumberField K] (J T D M : ℝ) : Family K 10 :=
  fun F B ↦ singleLineFourTwoHeavyRemaining K J T D M F B ∧
    ∀ (G : Poly K 8) (w : Vec ℝ 8),quotientFrame F T G w → let σ := Tuple.sort w; let u := w ∘ σ
    u 0+2*u 4≤1 → 2*u 1+u 5≤1 → 2*u 1+u 6≤1 → u 5≤1/2 → 50/19<∑ i ∈ Finset.univ.erase (σ 7),w i →
    1<u 0+u 2+u 6 ∧ ∀ p : Fin 8,6≤p → ∀ a∈(pderiv (σ p) G).support,∃ i j : Fin 2,
      a=quadraticMonomialIndex (σ (i.castAdd 6)) (σ (j.castAdd 6))

theorem singleLineFourTen_iff_binaryPencilMiddle (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] (J : ℝ) (ju : 1≤J) : singleLineFourTenCount K ↔
    ∀ T≥(1:ℝ),∀ D≥(1:ℝ),∃ M≥(1:ℝ),withEpsilon K 10 (singleLineFourBinaryPencilRemaining K J T D M) := by
  constructor
  · intro done T tu D du
    obtain ⟨M,mu,points⟩ := (singleLineFourTen_iff_twoHeavyMiddle seven K J ju).mp done T tu D du
    exact ⟨M,mu,points.monoFamily fun _ _ _ h ↦ h.1⟩
  intro next
  apply (singleLineFourTen_iff_threeRowMiddle seven K J ju).mpr
  intro T tu D du
  obtain ⟨E,eu,radical⟩ := threeRow_rankTwo_radical K D
  obtain ⟨V,_,counted⟩ := fourSingleLine_smallFiveSpace K E eu
  obtain ⟨M,mu,rest⟩ := next T tu D du
  refine ⟨max M V,mu.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨a,ap,count⟩ := (counted.union rest) ε ep
  refine ⟨a,ap,?_⟩
  rintro F geo B two ⟨⟨model,lo,hi,free,norm,space,frame⟩,noThree,all⟩
  have ⟨Q,qmodel,line,gen,small,_⟩ := model
  have shape : singleLineFiniteModel 4 F := ⟨Q,qmodel,line,gen,small⟩
  have cod := singleLineSmallFibres_singularCodim (f:=4) shape
  have bo : 1≤B := by linarith
  have coeff : coeffHeight F≤B := hi.le.trans ((Real.rpow_le_rpow_of_exponent_le bo
    (by norm_num : (19/25:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have shrink {a : ℝ} (le : a≤max M V) : shortFree F (a*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
  apply count F geo B two
  by_cases found : ∃ S : Submodule K (Vec K 10),finrank K S=5 ∧ kernelSpace F≤S ∧ (S:Set _)⊆singularCone F ∧ planeHeight S≤E*B^(3/2:ℝ)
  · exact Or.inl ⟨shape,coeff,shrink (le_max_right ..),found⟩
  refine Or.inr ⟨⟨model,lo,hi,shrink (le_max_left ..),norm,space,frame⟩,?_⟩
  intro G w q σ u four five six light outside
  have cross : 1<u 0+u 2+u 6 := by
    by_contra! fits
    obtain ⟨W,A,H,dw,price,flag⟩ := all G w q four five six light fits outside
    obtain ⟨U,_,dim,inside,sing,small⟩ := radical F B W A H geo cod two hi.le dw price flag
    exact found ⟨U,dim,inside,sing,small.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (33/25:ℝ)≤3/2)) (zero_le_one.trans eu))⟩
  obtain ⟨L,sur,values,weights,_⟩ := q
  exact ⟨cross,eightWeight_twoHeavyBinary (surjectiveQuotient_geoForm L sur geo values).1 weights cross⟩

end DimensionGrowth
