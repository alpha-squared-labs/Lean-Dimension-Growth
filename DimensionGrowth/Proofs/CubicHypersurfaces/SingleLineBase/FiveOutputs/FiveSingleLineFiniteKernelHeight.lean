/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavySingularSpace
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.SortedWeightRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineLightQuotient
import Mathlib.Algebra.MvPolynomial.Funext

/-! In a nine-dimensional arithmetic quotient the four lightest rows determine
an original ground-field singular space when two heavy directions cannot occur
in a cubic monomial. Its height uses only these four row widths. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The concrete joint kernel of the initial rows is singular if the remaining
coordinate directions are too heavy to occur together in a first derivative. -/
theorem nineVariable_sortedRows_singular {K : Type} [Field K] [NumberField K] {n m : ℕ} (hm : m<9)
    {F : Poly K n} {G : Poly K 9} {w : Vec ℝ 9} (L : Vec K n →ₗ[K] Vec K 9) (sur : Function.Surjective L)
    (geo : geoForm 3 F) (values : ∀ x,eval x F=eval (L x) G) (weights : normalWeights G w)
    (heavy : 1<w (Tuple.sort w 0)+2*w (Tuple.sort w ⟨m,hm⟩)) :
    ((sortedRows L w m hm).ker:Set _)⊆singularCone F := by
  let σ := Tuple.sort w
  let u := w ∘ σ
  let Z := sortedRows L w m hm
  have g := surjectiveQuotient_geoForm L sur geo values
  have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
  rw [eq,singularCone_surjectivePullback L sur]
  intro x hx
  have sort : Monotone u := Tuple.monotone_sort w
  have least (j : Fin 9) : u 0≤w j := (sort (Fin.zero_le (σ.symm j))).trans_eq (congrArg w (σ.apply_symm_apply j))
  have supp : supportedAtWeight w (u ⟨m,hm⟩) (L x) := sortedWeight_support w (L x) _ fun j lt ↦
    congrFun (show Z x=0 from hx) ⟨j.val,lt⟩
  apply (cubicHessian_self_zero_iff g.1 (L x)).mp
  funext j
  by_contra value
  have nz : cubicMixedPolar G (L x) (Pi.single j 1) (L x)≠0 := by
    rw [cubicMixedPolar_hessian g.1,single_one_dotProduct]
    exact value
  have cost := cubicMixedPolar_weight weights supp (show supportedAtWeight w (u 0) (Pi.single j (1:K)) from fun i _ ↦ least i) supp nz
  change 1<u 0+2*u ⟨m,hm⟩ at heavy
  linarith

/-- The kernel of the m lightest arithmetic rows is singular if every pair of
remaining coordinates has excessive weight in a cubic term. -/
theorem nineVariable_weightedKernelAt (K : Type) [Field K] [NumberField K]
    (n m : ℕ) (hm : m<9) (A d : ℝ) (unit : 1≤A) (hd : 0≤d) : ∃ D≥(1:ℝ), ∀ {F : Poly K n} {G : Poly K 9} {w : Vec ℝ 9},
      geoForm 3 F → quotientFrame F A G w → 1<w (Tuple.sort w 0)+2*w (Tuple.sort w ⟨m,hm⟩) →
      (∑ i : Fin m,w (Tuple.sort w ⟨i.val,i.isLt.trans hm⟩))≤d →
      ∃ S : Submodule K (Vec K n), finrank K S+m=n ∧ (S:Set _)⊆singularCone F ∧
        planeHeight S≤D*(coeffHeight F)^d := by
  obtain ⟨D,hd,price⟩ := sortedRows_ker_price K n 9 m hm A d unit hd
  refine ⟨D,hd,?_⟩
  rintro F G w geo ⟨L,sur,values,weights,_,box⟩ heavy cost
  obtain ⟨dim,ht⟩ := price F L w sur box cost
  exact ⟨_,dim,nineVariable_sortedRows_singular hm L sur geo values weights heavy,ht⟩

/-- Height of the original singular space from a budget on the first four rows. -/
theorem fiveSingleLineFinite_weightedKernelAt (K : Type) [Field K] [NumberField K]
    (n : ℕ) (A d : ℝ) (unit : 1≤A) (hd : 0≤d) : ∃ D≥(1:ℝ), ∀ {F : Poly K n} {G : Poly K 9} {w : Vec ℝ 9},
      geoForm 3 F → quotientFrame F A G w → 1<w (Tuple.sort w 0)+2*w (Tuple.sort w 4) →
      (∑ i : Fin 4,w (Tuple.sort w (i.castAdd 5)))≤d →
      ∃ S : Submodule K (Vec K n), finrank K S+4=n ∧ (S:Set _)⊆singularCone F ∧
        planeHeight S≤D*(coeffHeight F)^d :=
  nineVariable_weightedKernelAt K n 4 (by decide) A d unit hd

/-- The common kernel of the first four rows has relative Plücker height
at most a uniform multiple of the original coefficient height to the `23/19`.
Its codimension and singularity are asserted over the original field. -/
theorem fiveSingleLineFinite_weightedKernelHeight (K : Type) [Field K] [NumberField K]
    (n : ℕ) (A : ℝ) (unit : 1≤A) : ∃ D≥(1:ℝ), ∀ {F : Poly K n} {G : Poly K 9} {w : Vec ℝ 9},
      geoForm 3 F → effective F=9 → quotientFrame F A G w → ∀ p, (∀ j,w j≤w p) →
      75/19<∑ i ∈ Finset.univ.erase p,w i → 1<w (Tuple.sort w 0)+2*w (Tuple.sort w 4) →
      ∃ S : Submodule K (Vec K n), finrank K S+4=n ∧ (S:Set _)⊆singularCone F ∧
        planeHeight S≤D*(coeffHeight F)^(23/19:ℝ) := by
  obtain ⟨D,hd,kernel⟩ := fiveSingleLineFinite_weightedKernelAt K n A (23/19) unit (by norm_num)
  refine ⟨D,hd,?_⟩
  intro F G w geo eff frame p largest expensive heavy
  apply kernel geo frame heavy
  obtain ⟨L,sur,values,weights,_,_⟩ := frame
  have g := surjectiveQuotient_geoForm L sur geo values
  have r := (surjectiveQuotient_effective L sur values).symm.trans eff
  exact fiveSingleLineFinite_fourRowWeight g.1 r weights p largest expensive heavy

end DimensionGrowth
