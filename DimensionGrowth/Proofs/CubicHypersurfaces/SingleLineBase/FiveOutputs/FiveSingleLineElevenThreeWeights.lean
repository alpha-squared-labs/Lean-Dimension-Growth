/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineElevenNoPencil
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldHeavyPartials
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldHeavyPartials
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicFreeLinearFibres
import Mathlib.Algebra.MvPolynomial.Funext

/-! On the expensive three-direction range the three quadratic outputs
lie in the span of x₀², x₀x₁, x₀x₂ and x₁². -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [CharZero k]

@[expose] def elevenThreeHeavyTerms (σ : Equiv.Perm (Fin 9)) : Fin 4 → Fin 9 →₀ ℕ :=
  Fin.snoc (fun i : Fin 3 ↦ quadraticMonomialIndex (σ 0) (σ (i.castAdd 6))) (quadraticMonomialIndex (σ 1) (σ 1))

@[expose] def elevenThreeHeavySpan (k : Type) [Field k] (σ : Equiv.Perm (Fin 9)) : Submodule k (Poly k 9) :=
  Submodule.span k (Set.range (fun i ↦ monomial (elevenThreeHeavyTerms σ i) (1:k)))

omit [CharZero k] in
theorem elevenThreeHeavy_quadraticSpan {G : Poly k 9} (hom : G.IsHomogeneous 3) {w : Vec ℝ 9}
    (weights : normalWeights G w) (σ := Tuple.sort w) (sort : Monotone (w ∘ σ))
    (heavy : 1<w (σ 0)+w (σ 3)+w (σ 6)) (cut : 1<w (σ 1)+w (σ 2)+w (σ 6)) :
    Submodule.span k (Set.range (fun i : Fin 3 ↦ pderiv (σ (Fin.natAdd 6 i)) G))≤elevenThreeHeavySpan k σ := by
  change _ ≤ quadraticSpan k (elevenThreeHeavyTerms σ)
  apply partials_in_span hom weights
  intro a i j cost
  have top : w (σ 6)≤w (σ (Fin.natAdd 6 a)) := sort (show (6:Fin 9)≤Fin.natAdd 6 a by change 6≤6+a.val;omega)
  have pre (i) : (w ∘ σ) (σ.symm i)=w i := congrArg w (σ.apply_symm_apply i)
  have lt3 (i j : Fin 9) (price : w i+w j+w (σ (Fin.natAdd 6 a))≤1) : (σ.symm i).val<3 := by
    by_contra! four
    have low := (sort (Fin.zero_le (σ.symm j))).trans_eq (pre j)
    have hi := (sort (show (3:Fin 9)≤σ.symm i from four)).trans_eq (pre i)
    change w (σ 0)≤w j at low; change w (σ 3)≤w i at hi;linarith
  have first (i j : Fin 9) (price : w i+w j+w (σ (Fin.natAdd 6 a))≤1) (ni : i≠σ 0) (nj : j≠σ 0) : i=σ 1 := by
    have both (h : Fin 9) (ne : h≠σ 0) : 1≤σ.symm h := Fin.pos_iff_ne_zero.mpr
      (fun z ↦ ne ((σ.apply_symm_apply h).symm.trans (congrArg σ z)))
    have small : (σ.symm i).val<2 := by
      by_contra! ge
      have hi := (sort (show (2:Fin 9)≤σ.symm i from ge)).trans_eq (pre i)
      have lo := (sort (both j nj)).trans_eq (pre j)
      change w (σ 2)≤w i at hi; change w (σ 1)≤w j at lo;linarith
    have lower := both i ni
    have eq : σ.symm i=1 := Fin.ext (by change (σ.symm i).val=1;change 1≤(σ.symm i).val at lower;omega)
    exact (σ.apply_symm_apply i).symm.trans (congrArg σ eq)
  by_cases left : i=σ 0
  · let q : Fin 3 := ⟨(σ.symm j).val,lt3 j i (by linarith)⟩
    refine ⟨q.castSucc,?_⟩
    rw [elevenThreeHeavyTerms,Fin.snoc_castSucc]
    change quadraticMonomialIndex i j=quadraticMonomialIndex (σ 0) (σ (σ.symm j))
    rw [left,σ.apply_symm_apply]
  by_cases right : j=σ 0
  · let q : Fin 3 := ⟨(σ.symm i).val,lt3 i j cost⟩
    refine ⟨q.castSucc,?_⟩
    rw [elevenThreeHeavyTerms,Fin.snoc_castSucc]
    change quadraticMonomialIndex i j=quadraticMonomialIndex (σ 0) (σ (σ.symm i))
    rw [right,σ.apply_symm_apply];exact add_comm ..
  refine ⟨Fin.last 3,?_⟩
  rw [elevenThreeHeavyTerms,Fin.snoc_last,first i j cost left right,first j i (by linarith) right left]

/-- Under the singular-codimension-three restriction, an expensive
seven-row prefix forces both mixed quadratic terms to be absent. -/
theorem elevenThreeHeavy_forbiddenCosts {w : Vec ℝ 9} {G : Poly k 9}
    (geo : geoForm 3 G) (cod : singularCodim G 3) (weights : normalWeights G w)
    (four : w (Tuple.sort w 0)+2*w (Tuple.sort w 5)≤1)
    (invar : 2*w (Tuple.sort w 1)+w (Tuple.sort w 6)≤1)
    (price : 50/19<(∑ i : Fin 7,w (Tuple.sort w (i.castAdd 2)))) :
    1<w (Tuple.sort w 0)+w (Tuple.sort w 3)+w (Tuple.sort w 6) ∧
    1<w (Tuple.sort w 1)+w (Tuple.sort w 2)+w (Tuple.sort w 6) := by
  let u := w ∘ Tuple.sort w
  have order : Monotone u := Tuple.monotone_sort w
  have b : u 1+2*u 2≤1 := sortedWeight_noDoubleBoundary (s:=6) geo cod weights
  have p : 0≤u 0 := (weights.1 _).1
  have expand : (∑ i : Fin 7,w (Tuple.sort w (i.castAdd 2)))=u 0+u 1+u 2+u 3+u 4+u 5+u 6 := by
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add];rfl
  rw [expand] at price
  change u 0+2*u 5≤1 at four
  change 2*u 1+u 6≤1 at invar
  change 1<u 0+u 3+u 6 ∧ 1<u 1+u 2+u 6
  have f := order (by decide : (3:Fin 9)≤5)
  have g := order (by decide : (4:Fin 9)≤5)
  constructor
  · by_contra! le
    by_cases split : u 1≤1/4
    · linarith only [four,le,b,p,price,g,split]
    · linarith only [four,invar,b,p,price,f,g,le_of_not_ge split]
  · linarith only [four,p,price,f,g]

/-- If two light nonzero coordinates cannot both accompany the first
of the heavy three, the singular five-space is an invariant section
vertex, small enough for the two-direction bound. -/
theorem elevenThreeHeavy_invariantCount (K : Type) [Field K] [NumberField K] (A : ℝ) (one : 1≤A) :
    ∃ M≥(1:ℝ),withEpsilon K 11 (fun F B ↦ coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ∃ (G : Poly K 9) (w : Vec ℝ 9),quotientFrame F A G w ∧
      w (Tuple.sort w 0)+2*w (Tuple.sort w 5)≤1 ∧ 1<w (Tuple.sort w 0)+2*w (Tuple.sort w 6) ∧
      1<2*w (Tuple.sort w 1)+w (Tuple.sort w 6)) := by
  obtain ⟨D,du,prices⟩ := sortedRows_ker_price K 11 9 6 (by decide) A 3 one (by norm_num)
  obtain ⟨M,mu,count⟩ := linearSection_pair_shortFree K 11 (by decide) D du
  refine ⟨M,mu,fun ε pos ↦ ?_⟩
  obtain ⟨C,cp,pts⟩ := count ε pos
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨upper,free,G,w,⟨L,sur,values,weights,_,box⟩,four,heavy,inv⟩
  have cheap : (∑ i : Fin 6,w (Tuple.sort w ⟨i.val,by omega⟩))≤3 := by
    have half (i : Fin 6) : w (Tuple.sort w ⟨i.val,by omega⟩)≤1/2 := by
      have o : w (Tuple.sort w ⟨i.val,by omega⟩)≤w (Tuple.sort w 5) :=
        Tuple.monotone_sort w (show (⟨i.val,by omega⟩:Fin 9)≤5 by change i.val≤5;omega)
      linarith only [o,four,(weights.1 (Tuple.sort w 0)).1]
    exact (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ ↦ (1/2:ℝ)) fun i _ ↦ half i).trans_eq (by norm_num)
  obtain ⟨dim,ht⟩ := prices F L w sur box cheap
  let S := (sortedRows L w 6 (by decide)).ker
  have d : finrank K S=5 := by change finrank K S+6=11 at dim;omega
  have sing := nineVariable_sortedRows_singular (m:=6) (by decide) L sur geo values weights heavy
  refine pts F geo B two ⟨⟨_,S,sortedRows_invariantSection (s:=7) (m:=6) (by decide) (by decide) F G w L sur geo values weights inv,
    (fun x u v hu hv ↦ singularSubspace_secondDifference geo.1 sing x u v hu hv),by omega,ht.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans du))⟩,free⟩
  rw [d]
  calc (coeffHeight F)^(3:ℝ) ≤ (B^(19/25:ℝ))^(3:ℝ) := Real.rpow_le_rpow (Height.mulHeight_pos _).le upper (by norm_num)
       _ ≤ _ := by rw [←Real.rpow_mul (by linarith : 0≤B)];exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

end DimensionGrowth
