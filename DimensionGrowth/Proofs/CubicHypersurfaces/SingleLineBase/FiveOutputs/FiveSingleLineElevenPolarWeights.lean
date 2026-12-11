/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteKernelHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFinitePolarLocus
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.SmallSectionVertexProjective
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import Mathlib.Algebra.MvPolynomial.Funext

/-! Heights and actual polar dimensions of the remaining three- and two-
direction spaces of an eleven-coordinate arithmetic frame. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The three smallest weights always afford an eight-dimensional section
vertex, when the first weight is the only one that can accompany a heavy
variable and another nonzero coordinate in a cubic monomial. -/
theorem elevenWeight_firstThree_invariantCount (K : Type) [Field K] [NumberField K] (A : ℝ) (one : 1≤A) :
    ∃ M≥(1:ℝ),withEpsilon K 11 (fun F B ↦ singularCodim F 3 ∧ coeffHeight F≤B^(19/25:ℝ) ∧
      shortFree F (M*B) ∧ ∃ (G : Poly K 9) (w : Vec ℝ 9),quotientFrame F A G w ∧
      1<2*w (Tuple.sort w 1)+w (Tuple.sort w 3)) := by
  obtain ⟨D,du,prices⟩ := sortedRows_ker_price K 11 9 3 (by decide) A 3 one (by norm_num)
  obtain ⟨M,mu,count⟩ := smallInvariantSection_projective invariantVertexSmallHeight_proved K 11 D du
  refine ⟨M,mu,fun ε pos ↦ ?_⟩
  obtain ⟨C,cp,pts⟩ := count ε pos
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨cod,high,free,G,w,⟨L,sur,values,weights,_,box⟩,heavy⟩
  have normal : ¬singularCodim F 1 := fun ⟨r,hr,dr⟩ ↦ by
    obtain ⟨s,hs,ds⟩ := cod
    have eq : r=s := by exact_mod_cast hr.symm.trans hs
    omega
  have cost : (∑ i : Fin 3,w (Tuple.sort w ⟨i.val,by omega⟩))≤3 := by
    exact (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ ↦ (1:ℝ)) fun i _ ↦ (weights.1 _).2).trans_eq (by norm_num)
  obtain ⟨dim,ht⟩ := prices F L w sur box cost
  let E := (sortedRows L w 3 (by decide)).ker
  have e : finrank K E=8 := by change finrank K E+3=11 at dim;omega
  refine pts F geo B two ⟨normal,high,free,_,E,sortedRows_invariantSection (s:=7) (m:=3) (by decide)
    (by decide) F G w L sur geo values weights heavy,by omega,ht.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans du))⟩
  rw [e]
  calc (coeffHeight F)^(3:ℝ) ≤ (B^(19/25:ℝ))^(3:ℝ) := Real.rpow_le_rpow (Height.mulHeight_pos _).le high (by norm_num)
       _ ≤ _ := by rw [←Real.rpow_mul (by linarith : 0≤B)];exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

/-- In the two-direction range the first seven weights cost at most 21/8.
The inequality excludes precisely the lower-dimensional invariant-section
alternative in `elevenWeight_firstThree_invariantCount`. -/
theorem elevenWeight_sevenRowPrice {K : Type} [Field K] [CharZero K] {G : Poly K 9} {w : Vec ℝ 9}
    (geo : geoForm 3 G) (cod : singularCodim G 3) (weights : normalWeights G w)
    (two : w (Tuple.sort w 0)+2*w (Tuple.sort w 6)≤1)
    (sectionCost : 2*w (Tuple.sort w 1)+w (Tuple.sort w 3)≤1) :
    (∑ i : Fin 7,w (Tuple.sort w (i.castAdd 2)))≤21/8 := by
  let u := w ∘ Tuple.sort w
  have order : Monotone u := Tuple.monotone_sort w
  have b : u 1+2*u 2≤1 := sortedWeight_noDoubleBoundary (s:=6) geo cod weights
  have p : 0≤u 0 := (weights.1 _).1
  change u 0+2*u 6≤1 at two
  change 2*u 1+u 3≤1 at sectionCost
  have expand : (∑ i : Fin 7,w (Tuple.sort w (i.castAdd 2)))=u 0+u 1+u 2+u 3+u 4+u 5+u 6 := by
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add];rfl
  rw [expand]
  have f := order (by decide : (4:Fin 9)≤6)
  have g := order (by decide : (5:Fin 9)≤6)
  by_cases split : u 1≤1/4
  · linarith only [two,b,f,g,order (by decide : (3:Fin 9)≤6),p,split]
  · linarith only [two,b,f,g,p,sectionCost,le_of_not_ge split]

/-- Counting polar outputs uses the direction space modulo the true vertex
of the original equation. The same kernel supplies the Plücker height. -/
theorem elevenWeight_singularRows (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : m<9)
    (A d : ℝ) (one : 1≤A) (hd : 0≤d) : ∃ D≥(1:ℝ),∀ {F : Poly K 11} {G : Poly K 9} {w : Vec ℝ 9},
    geoForm 3 F → effective F=9 → quotientFrame F A G w → 1<w (Tuple.sort w 0)+2*w (Tuple.sort w ⟨m,hm⟩) →
    (∑ i : Fin m,w (Tuple.sort w ⟨i.val,i.isLt.trans hm⟩))≤d →
    ∃ S : Submodule K (Vec K 11),finrank K S+m=11 ∧ (S:Set _)⊆singularCone F ∧ directionalRank F S+m=9 ∧
      planeHeight S≤D*(coeffHeight F)^d := by
  obtain ⟨D,du,prices⟩ := sortedRows_ker_price K 11 9 m hm A d one hd
  refine ⟨D,du,?_⟩
  rintro F G w geo eff ⟨L,sur,values,weights,_,box⟩ heavy cost
  let E := (sortedRows L w m hm).ker
  obtain ⟨dim,ht⟩ := prices F L w sur box cost
  change finrank K E+m=11 at dim
  have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
  have vert := surjectiveQuotient_vertex_of_effective L sur G eq eff
  have kr : kernelSpace F=L.ker := by rw [kernelSpace,vert,Submodule.span_eq]
  have incl : kernelSpace F≤E := by
    rw [kr]
    intro x hx
    change sortedRows L w m hm x=0
    funext i
    change L x _=0
    rw [show L x=0 from hx];rfl
  have rk := smallRadical_polarRank F E incl
  have vd : effective F+finrank K (kernelSpace F)=11 := by
    rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq];exact (vertex_kernel_rank F).2
  exact ⟨E,dim,nineVariable_sortedRows_singular hm L sur geo values weights heavy,by omega,ht⟩

end DimensionGrowth
