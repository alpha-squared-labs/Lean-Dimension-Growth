/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFourWeightGeometry
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineSmallSpaceProjective
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavySingularSpace
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryAllHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.FiniteNormalSectionHessian
import Mathlib.Algebra.MvPolynomial.Funext

/-! The last four weighted coordinate directions in the effective quotient
give a singular space over the original field, including every vertex. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Height of the original singular space from a budget on the first four rows. -/
theorem singleLineFour_weightedKernelAt (K : Type) [Field K] [NumberField K]
    (n : ℕ) (A d : ℝ) (unit : 1≤A) (hd : 0≤d) : ∃ D≥(1:ℝ), ∀ {F : Poly K n} {G : Poly K 8} {w : Vec ℝ 8},
      geoForm 3 F → quotientFrame F A G w → 1<w (Tuple.sort w 0)+2*w (Tuple.sort w 4) →
      (∑ i : Fin 4,w (Tuple.sort w (i.castAdd 4)))≤d →
      ∃ S : Submodule K (Vec K n), finrank K S+4=n ∧ (S:Set _)⊆singularCone F ∧
        planeHeight S≤D*(coeffHeight F)^d := by
  classical
  obtain ⟨c,hc,height⟩ := commonKernel_height_le_widths K n
  refine ⟨c*(A^4*A^d),one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ unit) (Real.one_le_rpow unit hd)),?_⟩
  intro F G w geo frame heavy cost
  obtain ⟨L,sur,values,weights,_,box⟩ := frame
  let σ := Tuple.sort w
  let u := w ∘ σ
  have g := surjectiveQuotient_geoForm L sur geo values
  let Z : Vec K n →ₗ[K] Vec K 4 := LinearMap.pi fun i ↦ (LinearMap.proj (σ (i.castAdd 4))).comp L
  have onto : Function.Surjective Z := by
    intro y
    obtain ⟨x,hx⟩ := sur ((Fin.append y (0 : Vec K 4)) ∘ σ.symm)
    exact ⟨x,funext fun i ↦ by simp [Z,hx]⟩
  have dim := Z.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  refine ⟨Z.ker,by omega,?_,?_⟩
  · have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
    rw [eq,singularCone_surjectivePullback L sur]
    intro x hx
    have sort : Monotone u := Tuple.monotone_sort w
    have least (j : Fin 8) : u 0≤w j := (sort (Fin.zero_le (σ.symm j))).trans_eq (congrArg w (σ.apply_symm_apply j))
    have supp : supportedAtWeight w (u 4) (L x) := by
      intro j nz
      by_cases side : (σ.symm j).val<4
      · let i : Fin 4 := ⟨_,side⟩
        have key : σ (i.castAdd 4)=j := (congrArg σ (show i.castAdd 4=σ.symm j by rfl)).trans (σ.apply_symm_apply j)
        have vanish : L x (σ (i.castAdd 4))=0 := congrFun (show Z x=0 from hx) i
        exact False.elim (nz (key ▸ vanish))
      · exact (sort (show (4:Fin 8)≤σ.symm j from Nat.le_of_not_gt side)).trans_eq (congrArg w (σ.apply_symm_apply j))
    apply (cubicHessian_self_zero_iff g.1 (L x)).mp
    funext j
    by_contra value
    have nz : cubicMixedPolar G (L x) (Pi.single j 1) (L x)≠0 := by
      rw [cubicMixedPolar_hessian g.1,single_one_dotProduct]
      exact value
    have cost := cubicMixedPolar_weight weights supp (show supportedAtWeight w (u 0) (Pi.single j (1:K)) from fun i _ ↦ least i) supp nz
    change 1<u 0+2*u 4 at heavy
    linarith
  · let T (i : Fin 4) := A*(A*coeffHeight F)^(w (σ (i.castAdd 4)))
    let N := Z.toMatrix'
    have ontoMatrix : Function.Surjective N.mulVec := fun y ↦ by
      obtain ⟨x,hx⟩ := onto y
      exact ⟨x,(Z.toMatrix'_mulVec x).trans hx⟩
    have li : LinearIndependent K N.row := linearIndependent_iff_card_eq_finrank_span.mpr
      (by rw [Set.finrank,N.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp ontoMatrix])
    have row (i : Fin 4) (j : Fin n) : integralWidth (N.row i j) (T i) := by
      have basis : Pi.single j (1:K)∈integralBox K n 1 := by
        constructor
        · intro l; by_cases e : l=j <;> simp [e,Pi.single_eq_of_ne,isIntegral_zero,isIntegral_one]
        · intro l v; by_cases e : l=j <;> simp [e,Pi.single_eq_of_ne,zero_pow finrank_pos.ne']
      change integralWidth (L (Pi.single j 1) (σ (i.castAdd 4))) _
      simpa only [mul_one] using box 1 le_rfl ⟨_,basis,rfl⟩ (σ (i.castAdd 4))
    have ht := height 4 N.row T li (fun i ↦ ⟨fun j ↦ (row i j).1,fun j ↦ (row i j).2⟩)
    change planeHeight Z.toMatrix'.mulVecLin.ker≤_ at ht
    rw [LinearMap.mulVecLin_toMatrix'] at ht
    have hp : 1≤coeffHeight F := Height.one_le_mulHeight _
    have ah := one_le_mul_of_one_le_of_one_le unit hp
    apply ht.trans
    simp only [T,Finset.prod_mul_distrib,Fin.prod_const]
    rw [←Real.rpow_sum_of_pos (zero_lt_one.trans_le ah)]
    calc c*(A^4*(A*coeffHeight F)^(∑ i : Fin 4,w (σ (i.castAdd 4))))
         ≤ c*(A^4*(A*coeffHeight F)^d) := by gcongr
       _ = _ := by rw [Real.mul_rpow (zero_le_one.trans unit) (zero_le_one.trans hp)]; ring

set_option maxHeartbeats 800000 in
/-- In the strictly heavy case either the six widest sides already fit a
rectangle or the four light rows cut out a small singular space over K. -/
theorem singleLineFour_heavyKernelOrRectangle (K : Type) [Field K] [NumberField K]
    (n : ℕ) (A : ℝ) (unit : 1≤A) : ∃ D≥(1:ℝ), ∀ {F : Poly K n} {G : Poly K 8} {w : Vec ℝ 8}
      (B : ℝ), geoForm 3 F → singleLineFiniteModel 4 F → quotientFrame F A G w → 2≤B →
      coeffHeight F≤B^(19/25:ℝ) → 1<w (Tuple.sort w 0)+2*w (Tuple.sort w 4) →
      (∑ i : Fin 6,w (Tuple.sort w (Fin.natAdd 2 i)))≤50/19 ∨ smallSingularFourSpace F (D*B) := by
  obtain ⟨D,one,kernel⟩ := singleLineFour_weightedKernelAt K n A (25/19) unit (by norm_num)
  refine ⟨D,one,?_⟩
  intro F G w B geo shape frame two coeff heavy
  by_cases affordable : (∑ i : Fin 6,w (Tuple.sort w (Fin.natAdd 2 i)))≤50/19
  · exact Or.inl affordable
  right
  have saved := frame
  obtain ⟨L,sur,values,weights,_,_⟩ := frame
  have rank : effective F=8 := by
    obtain ⟨M,model,_,gen,_⟩ := shape
    exact genericallyFiniteNormal_effective geo.1 M model gen
  have rG := (surjectiveQuotient_effective L sur values).symm.trans rank
  have g := surjectiveQuotient_geoForm L sur geo values
  have shapeG : singleLineFiniteModel 4 G :=
    (geomNormal_iff_of_fullEffectiveQuotient (t:=4) (f:=4) (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1) F G L sur values rG).mp shape
  have cod := singleLineSmallFibres_singularCodim (f:=4) shapeG
  have full : ∃ x, 8≤(hessian (geometric G) x).rank := by
    obtain ⟨M,form,_,fin,_⟩ := shapeG
    obtain ⟨x,_,rk⟩ := M.genericallyFinite_sectionHessian (g.1.map _) form fin 0
    exact ⟨x,rk⟩
  obtain ⟨S,dim,sing,small⟩ := kernel geo saved heavy
    (eightWeight_fourLightRows g cod weights full (lt_of_not_ge affordable))
  refine ⟨S,dim,sing,small.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans one))⟩
  calc (coeffHeight F)^(25/19:ℝ) ≤ (B^(19/25:ℝ))^(25/19:ℝ) := Real.rpow_le_rpow (Height.mulHeight_pos _).le coeff (by norm_num)
       _ = B := by rw [←Real.rpow_mul (by linarith : 0≤B)]; norm_num

end DimensionGrowth
