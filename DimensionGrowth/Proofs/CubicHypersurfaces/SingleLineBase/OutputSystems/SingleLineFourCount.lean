/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFourBinaryPencilMiddle
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightTwoHeavySection
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightDoubleBoundary
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyHessian
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagRankThree
import Mathlib.Algebra.MvPolynomial.Funext

/-! The four-output single-line count over any fixed number field. Three
heavy rows give a small singular five-space. With exactly two, binary
polar support gives a small singular four-space with polar ranks at most two. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- On the two heavy directions each Hessian kills the common kernel
of the first two rows, including after pullback to the original space. -/
theorem eightWeight_binaryHessian_onHeavy {K : Type} [Field K] [NumberField K] {F : Poly K 10} {G : Poly K 8}
    {w : Vec ℝ 8} (L : Vec K 10 →ₗ[K] Vec K 8) (sur : Function.Surjective L) (geo : geoForm 3 F)
    (values : ∀ x,eval x F=eval (L x) G) (weights : normalWeights G w)
    (cross : 1<w (Tuple.sort w 0)+w (Tuple.sort w 2)+w (Tuple.sort w 6)) :
    ∀ h∈(sortedRows L w 6 (by decide)).ker,(hessian F h).rank≤2 := by
  let σ := Tuple.sort w
  let u := w ∘ σ
  have ord : Monotone u := Tuple.monotone_sort w
  have least (i) : u 0≤w i := (ord (Fin.zero_le (σ.symm i))).trans_eq (congrArg w (σ.apply_symm_apply i))
  have hom := (surjectiveQuotient_geoForm L sur geo values).1
  have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
  let Z := sortedRows L w 2 (by decide)
  have d := Z.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (sortedRows_surjective L w 2 (by decide) sur),finrank_top,finrank_fin_fun,finrank_fin_fun] at d
  have support {m : ℕ} (hm : m<8) (x : Vec K 10) (hx : x∈(sortedRows L w m hm).ker) :
      supportedAtWeight w (u ⟨m,hm⟩) (L x) := sortedWeight_support w (L x) _ fun j hj ↦
    congrFun (show sortedRows L w m hm x=0 from hx) ⟨j.val,hj⟩
  intro h hh
  have incl : Z.ker≤(hessian F h).mulVecLin.ker := by
    intro z hz
    funext i
    change ((hessian F h)*ᵥz) i=0
    rw [←single_one_dotProduct i ((hessian F h)*ᵥz),←cubicMixedPolar_hessian geo.1]
    by_contra nz
    have pull : cubicMixedPolar F h (Pi.single i 1) z=cubicMixedPolar G (L h) (L (Pi.single i 1)) (L z) := by
      simp only [eq,cubicMixedPolar,polar_linearPullback,eval_linearPullback,map_zero]
    have fit := cubicMixedPolar_weight weights (support (m:=6) (by decide) h hh)
      (show supportedAtWeight w (u 0) (L (Pi.single i 1)) from fun j _ ↦ least j)
      (support (m:=2) (by decide) z hz) (pull ▸ nz)
    change 1<u 0+u 2+u 6 at cross
    change u 6+u 0+u 2≤1 at fit
    linarith only [fit,cross]
  have lower := Submodule.finrank_mono incl
  have rank := (hessian F h).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at rank
  have cap : 2+finrank K Z.ker=10 := d
  have lowerK : finrank K Z.ker≤finrank K (hessian F h).mulVecLin.ker := lower
  have total : (hessian F h).rank+finrank K (hessian F h).mulVecLin.ker=10 := rank
  omega

theorem singleLineFourTen_count (seven : Claim.cubicSevenfolds) (K : Type) [Field K] [NumberField K] : singleLineFourTenCount K := by
  apply (singleLineFourTen_iff_binaryPencilMiddle seven K 1 le_rfl).mpr
  intro T tu D du
  obtain ⟨P,pu,price₅⟩ := sortedRows_ker_price K 10 8 5 (by decide) T (5/3) tu (by norm_num)
  obtain ⟨Q,qu,price₆⟩ := sortedRows_ker_price K 10 8 6 (by decide) T (5/2) tu (by norm_num)
  obtain ⟨V,vu,fiveCount⟩ := fourSingleLine_smallFiveSpace K P pu
  obtain ⟨M,_,binaryCount⟩ := lowPolarSpace_projective K 10 4 (by decide) (by decide) Q qu
  refine ⟨max V M,vu.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨c,cp,count⟩ := (fiveCount.union binaryCount) ε ep
  refine ⟨c,cp,?_⟩
  rintro F geo B two ⟨⟨model,lo,hi,free,norm,space,G,w,frame,four,five,heavy,large,six,outside,comb⟩,binary⟩
  have ⟨N,form,line,gen,small,_⟩ := model
  have shape : singleLineFiniteModel 4 F := ⟨N,form,line,gen,small⟩
  have cod := singleLineSmallFibres_singularCodim (f:=4) shape
  have eff : effective F=8 := genericallyFiniteNormal_effective geo.1 N form gen
  have ⟨L,sur,values,weights,_,box⟩ := frame
  have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
  have gc := (singularCodim_surjectiveQuotient_of_pullback L sur eq 3).mp cod
  have double := eightWeight_noDoubleBoundary (surjectiveQuotient_geoForm L sur geo values) gc weights
  let σ := Tuple.sort w
  let u := w ∘ σ
  have ord : Monotone u := Tuple.monotone_sort w
  change u 1+2*u 2≤1 at double
  change u 0+2*u 4≤1 at four
  change 2*u 1+u 5≤1 at five
  have bo : 1≤B := by linarith
  have hp : 0<coeffHeight F := Height.mulHeight_pos _
  have cost {a b : ℝ} (ap : 0≤a) (le : (19/25)*a≤b) : (coeffHeight F)^a≤B^b :=
    (Real.rpow_le_rpow hp.le hi.le ap).trans (((Real.rpow_mul (by linarith : 0≤B) ..).symm).le.trans
      (Real.rpow_le_rpow_of_exponent_le bo le))
  have coeff : coeffHeight F≤B := hi.le.trans ((Real.rpow_le_rpow_of_exponent_le bo
    (by norm_num : (19/25:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have shrink {a : ℝ} (le : a≤max V M) : shortFree F (a*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
  apply count F geo B two
  by_cases high : 1/2<u 5
  · let S := (sortedRows L w 5 (by decide)).ker
    have budget : (∑ i : Fin 5,w (σ ⟨i.val,i.isLt.trans (by decide : 5<8)⟩))≤5/3 := by
      simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
      change u 0+u 1+u 2+u 3+u 4≤5/3
      linarith only [double,four,ord (by decide : (1:Fin 8)≤2),ord (by decide : (3:Fin 8)≤4)]
    have ⟨dim,height⟩ := price₅ F L w sur box budget
    have dimS : finrank K S=5 := by change finrank K S+5=10 at dim;omega
    have ker : L.ker=kernelSpace F := by
      apply Submodule.eq_of_le_of_finrank_le
      · intro x hx
        apply Submodule.subset_span
        change polar F x=0
        rw [eq,polar_linearPullback,LinearMap.mem_ker.mp hx,show polar G 0=0 by simp [polar],map_zero]
      have dk := L.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dk
      have de : effective F+finrank K (kernelSpace F)=10 := by
        rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq];exact (vertex_kernel_rank F).2
      omega
    have inside : kernelSpace F≤S := by
      rw [←ker];intro v hv;funext i
      change L v _=0;rw [LinearMap.mem_ker.mp hv];rfl
    exact Or.inl ⟨shape,coeff,shrink (le_max_left ..),S,dimS,inside,
      sortedRows_kernel_singular_of_half (m:=5) (by decide) L sur geo values weights high,
      height.trans (mul_le_mul_of_nonneg_left (cost (by norm_num) (by norm_num : (19/25:ℝ)*(5/3)≤3/2)) (zero_le_one.trans pu))⟩
  let S := (sortedRows L w 6 (by decide)).ker
  have budget : (∑ i : Fin 6,w (σ ⟨i.val,i.isLt.trans (by decide : 6<8)⟩))≤5/2 := by
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
    change u 0+u 1+u 2+u 3+u 4+u 5≤5/2
    have pos : 0≤u 0 := (weights.1 _).1
    have cap : u 5≤1 := (weights.1 _).2
    linarith only [four,five,pos,cap,ord (by decide : (2:Fin 8)≤4),ord (by decide : (3:Fin 8)≤4)]
  have ⟨dim,height⟩ := price₆ F L w sur box budget
  have dimS : finrank K S=4 := by change finrank K S+6=10 at dim;omega
  have cross := (binary G w frame four five six (le_of_not_gt high) outside).1
  have paid := height.trans (mul_le_mul_of_nonneg_left (cost (by norm_num) (by norm_num : (19/25:ℝ)*(5/2)≤2)) (zero_le_one.trans qu))
  exact Or.inr ⟨cod,coeff,shrink (le_max_right ..),S,dimS,
    sortedRows_kernel_singular_of_half (m:=6) (by decide) L sur geo values weights heavy,
    by convert paid using 2; norm_num,by convert paid using 2; norm_num,eightWeight_binaryHessian_onHeavy L sur geo values weights cross,
    normalFlag_radical_rankTwo geo.1 S (by omega)⟩

/-- Four-output single-line cubics with generically finite normal map and
one-dimensional nonzero fibres satisfy the original count in all dimensions. -/
theorem singleLineFourFinite_count (seven : Claim.cubicSevenfolds) (K : Type) [Field K] [NumberField K]
    (n : ℕ) : withEpsilon K n (fun F _ ↦ singleLineFiniteModel 4 F) :=
  (singleLineFour_iff_ten seven K).mpr (singleLineFourTen_count seven K) n

end DimensionGrowth
