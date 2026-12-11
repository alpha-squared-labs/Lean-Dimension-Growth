/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenMixedPolars
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineElevenPolarWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFinitePolarCuts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.SmallSectionVertexProjective
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagRankThree
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import Mathlib.Algebra.MvPolynomial.Funext

/-! The two-heavy branch in ten original coordinates. Both types of
polar pencils on the three-space are affordable up to coefficient
height B^(8/21). The first three rows yield an invariant section at
all coefficient heights under the complementary inequality. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- In an effective nine-variable cubic, a rational singular three-space
of height O(B) containing the vertex has two independent polar outputs.
A regular member leaves at most four exceptional quadric sections. -/
theorem fiveSingleLineTen_smallThreeSpace (K : Type) [Field K] [NumberField K] (D : ℝ) (du : 1≤D) :
    ∃ M≥(1:ℝ),withEpsilon K 10 (fun F B ↦ singularCodim F 3 ∧ effective F=9 ∧ coeffHeight F≤B ∧ shortFree F (M*B) ∧
      ∃ S : Submodule K (Vec K 10),finrank K S=3 ∧ kernelSpace F≤S ∧ (S:Set _)⊆singularCone F ∧ planeHeight S≤D*B) := by
  obtain ⟨V,vu,regular⟩ := finiteLowPolarCuts_projective K 10 7 (by decide) D 4 du (by norm_num)
  obtain ⟨M,_,low⟩ := lowPolarSpace_projective K 10 3 (by decide) (by decide) D du
  refine ⟨max V M,vu.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := (regular.union low) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨cod,eff,height,free,S,dim,inside,sing,price⟩
  have bo : 1≤B := by linarith
  have shrink {a : ℝ} (le : a≤max V M) : shortFree F (a*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
  apply count F geo B two
  by_cases high : ∃ h∈S,3≤effective (polar F h)
  · have directions := smallRadical_polarRank F S inside
    have vertex : effective F+finrank K (kernelSpace F)=10 := by
      rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq];exact (vertex_kernel_rank F).2
    exact Or.inl ⟨shrink (le_max_left ..),S,by omega,sing,by convert price using 2;norm_num,
      finiteLowPolarCuts_of_pencil geo.1 S (by omega) high⟩
  have amount : planeHeight S≤D*B^((3:ℝ)/2) := price.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le bo (by norm_num))) (zero_le_one.trans du))
  refine Or.inr ⟨cod,height,shrink (le_max_right ..),S,dim,sing,by simpa using price,amount,?_,
    normalFlag_radical_rankTwo geo.1 S (by omega)⟩
  intro h hh
  rw [←cubicHessianMap_apply geo.1]
  exact (quadricHessian_rank_effective (cubicPolar_homogeneous geo.1 h)).le.trans
    (by by_contra! bad;exact high ⟨h,hh,bad⟩)

/-- Include the full coefficient range when the actual seven-row budget
fits, and the entire interval through B^(8/21) in every two-heavy frame. -/
theorem fiveSingleLineTen_twoHeavyCutoff (K : Type) [Field K] [NumberField K] (A : ℝ) (au : 1≤A) :
    ∃ M≥(1:ℝ),withEpsilon K 10 (fun F B ↦ singularCodim F 3 ∧ effective F=9 ∧ coeffHeight F≤B^(19/25:ℝ) ∧
      shortFree F (M*B) ∧ ∃ (G : Poly K 9) (w : Vec ℝ 9),quotientFrame F A G w ∧
        let σ := Tuple.sort w;let u := w ∘ σ
        u 0+2*u 6≤1 ∧ 1<u 0+2*u 7 ∧
        (coeffHeight F≤B^(8/21:ℝ) ∨ (∑ i : Fin 7,u (i.castAdd 2))≤25/19 ∨ 1<2*u 1+u 3)) := by
  obtain ⟨P,pu,price⟩ := sortedRows_ker_price K 10 9 7 (by decide) A (21/8) au (by norm_num)
  obtain ⟨Q,qu,cheap⟩ := sortedRows_ker_price K 10 9 7 (by decide) A (25/19) au (by norm_num)
  obtain ⟨R,ru,rows⟩ := sortedRows_ker_price K 10 9 3 (by decide) A 3 au (by norm_num)
  obtain ⟨V,vu,sectionCount⟩ := smallInvariantSection_projective invariantVertexSmallHeight_proved K 10 R ru
  obtain ⟨T,_,small⟩ := fiveSingleLineTen_smallThreeSpace K (max P Q) (pu.trans (le_max_left ..))
  refine ⟨max V T,vu.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := (sectionCount.union small) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨cod,eff,height,free,G,w,frame,light,heavy,range⟩
  obtain ⟨L,sur,values,weights,_,box⟩ := frame
  let σ := Tuple.sort w
  let u := w ∘ σ
  have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
  have cg := (singularCodim_surjectiveQuotient_of_pullback L sur eq 3).mp cod
  have bo : 1≤B := by linarith
  have hp : 0<coeffHeight F := Height.mulHeight_pos _
  have budget {a b d : ℝ} (fh : coeffHeight F≤B^a) (bp : 0≤b) (cap : a*b≤d) : (coeffHeight F)^b≤B^d :=
    (Real.rpow_le_rpow hp.le fh bp).trans (((Real.rpow_mul (by linarith : 0≤B) ..).symm).le.trans
      (Real.rpow_le_rpow_of_exponent_le bo cap))
  have shrink {a : ℝ} (le : a≤max V T) : shortFree F (a*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
  apply count F geo B two
  by_cases inv : 1<2*u 1+u 3
  · let E := (sortedRows L w 3 (by decide)).ker
    have maxCost : (∑ i : Fin 3,w (σ ⟨i.val,i.isLt.trans (by decide : 3<9)⟩))≤3 :=
      (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ ↦ (1:ℝ)) fun i _ ↦ (weights.1 _).2).trans_eq (by norm_num)
    obtain ⟨dim,ht⟩ := rows F L w sur box maxCost
    have dE : finrank K E=7 := by change finrank K E+3=10 at dim;omega
    have normal : ¬singularCodim F 1 := by
      obtain ⟨i,di,hi⟩ := cod;rintro ⟨j,dj,hj⟩;have eq : i=j := by exact_mod_cast di.symm.trans dj
      omega
    exact Or.inl ⟨normal,height,shrink (le_max_left ..),_,E,sortedRows_invariantSection (s:=7) (m:=3) (by decide)
      (by decide) F G w L sur geo values weights inv,by omega,ht.trans (mul_le_mul_of_nonneg_left
      (budget height (by norm_num) (by rw [dE];norm_num)) (zero_le_one.trans ru))⟩
  let S := (sortedRows L w 7 (by decide)).ker
  have unitPQ : 0≤max P Q := zero_le_one.trans (pu.trans (le_max_left ..))
  have smallPrice : finrank K S=3 ∧ planeHeight S≤(max P Q)*B := by
    rcases range with low | cost | active
    · have bin := elevenWeight_sevenRowPrice (surjectiveQuotient_geoForm L sur geo values) cg weights light (le_of_not_gt inv)
      obtain ⟨dim,ht⟩ := price F L w sur box bin
      have cap := (budget low (by norm_num) (by norm_num : (8/21:ℝ)*(21/8)≤1)).trans_eq (Real.rpow_one _)
      exact ⟨by change finrank K S+7=10 at dim;omega,
        ht.trans (mul_le_mul (le_max_left ..) cap (Real.rpow_nonneg hp.le _) unitPQ)⟩
    · obtain ⟨dim,ht⟩ := cheap F L w sur box cost
      have cap := (budget height (by norm_num) (by norm_num : (19/25:ℝ)*(25/19)≤1)).trans_eq (Real.rpow_one _)
      exact ⟨by change finrank K S+7=10 at dim;omega,
        ht.trans (mul_le_mul (le_max_right ..) cap (Real.rpow_nonneg hp.le _) unitPQ)⟩
    exact (inv active).elim
  have vert := surjectiveQuotient_vertex_of_effective L sur G eq eff
  have inside : kernelSpace F≤S := by
    rw [kernelSpace,vert,Submodule.span_eq];intro v hv;funext i
    change L v _=0;rw [LinearMap.mem_ker.mp hv];rfl
  have coeff := height.trans ((Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (19/25:ℝ)≤1)).trans_eq (Real.rpow_one _))
  exact Or.inr ⟨cod,eff,coeff,shrink (le_max_right ..),S,smallPrice.1,inside,
    nineVariable_sortedRows_singular (m:=7) (by decide) L sur geo values weights heavy,smallPrice.2⟩

end DimensionGrowth
