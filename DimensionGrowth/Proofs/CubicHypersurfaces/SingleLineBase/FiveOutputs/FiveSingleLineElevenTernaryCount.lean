/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTwoMultipliers
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineElevenBinaryClasses
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicFreeLinearFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.IndependentInvariantDirections
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankTwo
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The entire three-heavy-direction box in eleven original coordinates.
A full-dimensional space of common-factor polars extends the invariant
hyperplane to the whole singular kernel. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem fullMultiplier_invariant {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (S V : Submodule K (Vec K n)) (sub : V≤S) (a : Vec K n) (na : a≠0)
    (L : V →ₗ[K] Vec K n) (factor : ∀ h : V,polar F h.val=linForm a*linForm (L h))
    (sing : (S:Set _)⊆singularCone F) (inside : S≤(dotProductEquiv K _ a).ker)
    (enough : directionalRank F S≤finrank K L.range) : invariantSection F
      (dotProductEquiv K _ a).ker S := by
  let D := Fintype.linearCombination K (fun i ↦ pderiv i F)
  let P := D.comp S.subtype
  let Q := D.comp V.subtype
  have linearZero (v : Vec K n) (nil : linForm v=0) : v=0 := by
    funext i;have e := congrArg (pderiv i) nil;simpa [pderiv_linForm] using e
  have ker : Q.ker=L.ker := by
    ext h
    change polar F h.val=0 ↔ L h=0
    rw [factor]
    exact ⟨fun e ↦ linearZero _ ((mul_eq_zero.mp e).resolve_left (fun z ↦ na (linearZero a z))),fun
      e ↦ by simp [e,linForm]⟩
  have rankQ := Q.finrank_range_add_finrank_ker
  have rankL := L.finrank_range_add_finrank_ker
  rw [ker] at rankQ
  have rp : finrank K P.range=directionalRank F S := by
    have e : P.range=S.map D :=
      by rw [show P=D.comp S.subtype from rfl,LinearMap.range_comp,S.range_subtype]
    have im : S.map D=Submodule.span K ((polar F) '' (S:Set _)) := by
      calc S.map D=Submodule.span K (D '' (S:Set _)) := by simpa only [Submodule.span_eq] using
        (Submodule.map_span D (S:Set _))
           _=_ := rfl
    rw [e,im];rfl
  have onto : Q.range=P.range := Submodule.eq_of_le_of_finrank_le
    (by rintro _ ⟨v,rfl⟩;exact ⟨⟨v,sub v.property⟩,rfl⟩) (by omega)
  have dim := (dotProductEquiv K _ a).finrank_ker_add_one_of_ne_zero
    ((dotProductEquiv K _).map_ne_zero_iff.mpr na)
  refine ⟨by simpa only [finrank_fin_fun] using dim,inside,?_⟩
  intro x hx v hv
  obtain ⟨u,eq⟩ := (show P ⟨v,hv⟩∈Q.range from onto ▸ ⟨⟨v,hv⟩,rfl⟩)
  have fac : polar F v=linForm a*linForm (L u) := (show polar F u.val=polar F v from eq).symm.trans
    (factor u)
  have val : eval x (linForm a)=a ⬝ᵥ x := by simp [linForm,dotProduct]
  have zero : eval x (polar F v)=0 := by rw [fac,map_mul,val,show a ⬝ᵥ x=0 from hx,zero_mul]
  rw [cubic_add_polars hom,(sing hv).1,zero,eval_polar_eq_dot_gradient,show gradientAt F v=0
    from funext (sing hv).2]
  simp [dot]

/-- A ternary polar system in nine effective variables, at the two height
budgets used for the original quotient classes and for an invariant section. -/
theorem ternaryPolar_budgetedBox (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 9≤n) (A η : ℝ)
  (one : 1≤A) (pos : 0<η) :
    ∃ C>(0:ℝ),∀ (F : Poly K n) (G : Poly K 9) (w : Vec ℝ 9) (B : ℝ),
      geoForm 3 F → singularCodim F 3 → effective F=9 → 2≤B → coeffHeight F≤B →
        (coeffHeight F)^(5/2:ℝ)≤B^(n-8) →
      (coeffHeight F)^(5/2:ℝ)≤B^(((n:ℝ)-6)/2) → shortFree F B →
      quotientFrame F A G w → let σ := Tuple.sort w
      w (σ 0)+2*w (σ 5)≤1 → 1<w (σ 0)+2*w (σ 6) →
      Submodule.span K
        (Set.range (fun i : Fin 3 ↦ pderiv (σ (Fin.natAdd 6 i)) G))≤elevenThreeHeavySpan K σ →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η)) := by
  classical
  obtain ⟨p,pu,prices⟩ := sortedRows_ker_price K n 9 6 (by decide) A (5/2) one (by norm_num)
  let D := max p (A^2)
  have du : 1≤D := pu.trans (le_max_left ..)
  obtain ⟨c,hc,complement⟩ := ternaryPolar_exceptCommonFactor K n hn A η one pos
  obtain ⟨g,hg,common⟩ := commonFactor_twoMultiplierClassPoints K n (by omega) D η du pos
  obtain ⟨d,hd,inv⟩ := linearSection_pair_zeroBox K n hn p η pu pos
  refine ⟨max d (c+g),hd.trans_le (le_max_left ..),?_⟩
  rintro F G w B geo cod eff big fh budget half free ⟨L,sur,values,weights,_,box⟩ σ four heavy mask
  let S := (sortedRows L w 6 (by decide)).ker
  let a := L.toMatrix'.row (σ 0)
  obtain ⟨V,sub,⟨l,factor⟩,others⟩ :=
    complement F G w L B geo cod big fh budget free sur values weights box four heavy mask
  have sing := nineVariable_sortedRows_singular (m:=6) (by decide) L sur geo values weights heavy
  have cost := elevenThreeHeavy_prefixCost (weights.1 _).1 four
  obtain ⟨dim,ht⟩ := prices F L w sur box cost
  change finrank K S+6=n at dim
  have bp : 0<B := by linarith
  have bo : 1≤B := by linarith
  have read (x : Vec K n) : a ⬝ᵥ x=L x (σ 0) := congrFun (L.toMatrix'_mulVec x) _
  have na : a≠0 := by
    obtain ⟨x,e⟩ := sur (Pi.single (σ 0) 1)
    intro z;have val := read x;rw [z,zero_dotProduct,e,Pi.single_eq_same]
      at val;exact zero_ne_one val
  have inside : S≤(dotProductEquiv K _ a).ker := by
    intro x hx
    change a ⬝ᵥ x=0
    exact (read x).trans (congrFun (show sortedRows L w 6 (by decide) x=0 from hx) 0)
  have boost {z : ℝ} (le : z≤max d (c+g)) : z*B^((n:ℝ)-2+η)≤max d (c+g)*B^((n:ℝ)-2+η) :=
    mul_le_mul_of_nonneg_right le (Real.rpow_nonneg bp.le _)
  by_cases low : finrank K l.range≤2
  · have reps : planeHeight S≤D*B^(finrank K S-2) := by
      rw [show finrank K S-2=n-8 by omega]
      exact ht.trans (mul_le_mul (le_max_left ..) budget
        (Real.rpow_nonneg (Height.mulHeight_pos _).le _) (zero_le_one.trans du))
    have wide : B≤B^D := (Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le bo du)
    have row := (ternaryFrame_rowHeight one w L weights box (σ 0)).trans
      (mul_le_mul (le_max_right p (A^2))
      (fh.trans wide) (Height.mulHeight_pos _).le (zero_le_one.trans du))
    have points := common F S V a l B (zeroBox F B) geo cod big free
      ((fh.trans wide).trans (le_mul_of_one_le_left (Real.rpow_nonneg bp.le _) du))
        Set.Subset.rfl sing
      (by omega) reps sub na row factor low
    have all := (others.union points).subset (S:=zeroBox F B) (by
      intro x hx
      by_cases hit : x∈polarClassPointsIn S V (zeroBox F B)
      · exact Or.inr hit
      · exact Or.inl ⟨hx,hit⟩)
    exact all.weaken ((le_of_eq (add_mul c g _).symm).trans (boost (le_max_right ..)))
  · have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦
    (values x).trans (eval_linearPullback L x G).symm
    have vert := surjectiveQuotient_vertex_of_effective L sur G eq eff
    have kr : kernelSpace F=L.ker := by rw [kernelSpace,vert,Submodule.span_eq]
    have ks : kernelSpace F≤S := by
      rw [kr];intro x hx;change sortedRows L w 6 (by decide) x=0
      funext i;change L x _=0;rw [show L x=0 from hx];rfl
    have rank := smallRadical_polarRank F S ks
    have vd : effective F+finrank K (kernelSpace F)=n := by
      rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq];exact (vertex_kernel_rank F).2
    have invariant :=  fullMultiplier_invariant geo.1 S V sub a na l factor sing inside (by omega)
    have normal : ¬singularCodim F 1 := fun ⟨r,hr,dr⟩ ↦ by
      obtain ⟨s,hs,ds⟩ := cod
      have e : r=s := by exact_mod_cast hr.symm.trans hs
      omega
    have counted := inv F _ S B geo normal big fh free invariant (by omega)
      (ht.trans (mul_le_mul_of_nonneg_left (by
        have e : (finrank K S:ℝ)+6=n := by exact_mod_cast dim
        simpa only [show ((n:ℝ)-6)/2=(finrank K S:ℝ)/2 by linarith] using half)
          (zero_le_one.trans pu))) (fun x u v hu hv ↦
          singularSubspace_secondDifference geo.1 sing x u v hu hv)
    exact counted.weaken (boost (le_max_left ..))

theorem elevenThreeHeavy_box (K : Type) [Field K] [NumberField K] (A η : ℝ) (one : 1≤A)
  (pos : 0<η) :
    ∃ C>(0:ℝ),∀ (F : Poly K 11) (G : Poly K 9) (w : Vec ℝ 9) (B : ℝ),
      geoForm 3 F → singularCodim F 3 → effective F=9 → 2≤B → coeffHeight F≤B → shortFree F B →
      quotientFrame F A G w → let σ := Tuple.sort w
      w (σ 0)+2*w (σ 5)≤1 → 1<w (σ 0)+2*w (σ 6) →
      Submodule.span K
        (Set.range (fun i : Fin 3 ↦ pderiv (σ (Fin.natAdd 6 i)) G))≤elevenThreeHeavySpan K σ →
      CardBound (zeroBox F B) (C*B^(9+η)) := by
  obtain ⟨C,cp,count⟩ := ternaryPolar_budgetedBox K 11 (by decide) A η one pos
  refine ⟨C,cp,?_⟩
  intro F G w B geo cod eff two height free
  have bound : (coeffHeight F)^(5/2:ℝ)≤B^(5/2:ℝ) :=
    Real.rpow_le_rpow (Height.mulHeight_pos _).le height (by norm_num)
  have cap : (coeffHeight F)^(5/2:ℝ)≤B^(11-8:ℕ) := bound.trans (by
    rw [show B^(11-8:ℕ)=B^(3:ℝ) from (Real.rpow_natCast B 3).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  simpa only [Nat.cast_ofNat,show (11:ℝ)-2=9 by norm_num] using count F G w B geo cod eff two
    height cap
    (by convert bound using 2 <;> norm_num) free

end DimensionGrowth
