/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.LargeInvariantFibreUniqueness
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SmallSingularSpaceCount
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankTwo
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineHessian
import Mathlib.Algebra.MvPolynomial.Funext

/-! Count in a ten-coordinate box using a singular vector five-space of height
at most B^(3/2). One fixed proper polar cut contains every exceptional
large invariant fibre when the five-space itself is not section-invariant. -/
public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

private theorem largeInvariant_commonDirection {K : Type} [Field K] [NumberField K]
    {F : Poly K 10} (hom : F.IsHomogeneous 3) (eff : effective F=9) (S : Submodule K (Vec K 10))
    (dim : finrank K S=5) (whole : ¬∃ H, invariantSection F H S) :
    ∃ h : Vec K 10, polar F h≠0 ∧ ∀ E≤S, 4≤finrank K E → (∃ H, invariantSection F H E) → h∈E := by
  have nonzero (E : Submodule K (Vec K 10)) (large : 4≤finrank K E) : ∃ h∈E, polar F h ≠ 0 := by
    by_contra! none
    have inc : E≤kernelSpace F := fun x hx ↦ Submodule.subset_span (show x∈vertex F from none x hx)
    have cap := Submodule.finrank_mono inc
    have vdim : effective F + finrank K (kernelSpace F)=10 := by
      rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq];exact (vertex_kernel_rank F).2
    omega
  by_cases possible : ∃ E≤S, 4≤finrank K E ∧ ∃ H, invariantSection F H E
  · obtain ⟨E,sub,large,H,inv⟩ := possible
    obtain ⟨h,inside,live⟩ := nonzero E large
    refine ⟨h,live,?_⟩
    rintro T ts big ⟨J,act⟩
    exact singularFiveSpace_largeInvariant_unique K hom eff S dim whole sub ts large big inv
      act ▸ inside
  obtain ⟨h,_,live⟩ := nonzero S (by omega)
  exact ⟨h,live,fun E sub big inv ↦ (possible ⟨E,sub,big,inv⟩).elim⟩

theorem singularFiveSpace_ten_rankEightBox (K : Type) [Field K] [NumberField K]
    (D ε : ℝ) (unit : 1≤D) (ep : 0<ε) :
    ∃ C>0, ∀ (F : Poly K 10) (S : Submodule K (Vec K 10)) (B : ℝ),
      geoForm 3 F → effective F=9 → ¬singularCodim F 1 → 2≤B → coeffHeight F≤B → shortFree F B →
      finrank K S=5 → (S:Set _)⊆singularCone F → planeHeight S≤D*B^(3/2:ℝ) →
      (∃ x : Vec (Alg K) 10, eval x (geometric F)=0 ∧ 8≤(hessian (geometric F) x).rank) →
      CardBound (zeroBox F B) (C*B^((10:ℝ)-2+ε)) := by
  obtain ⟨s,sp,sectionBound⟩ := linearSection_pair_zeroBox K 10 (by decide) D ε unit ep
  obtain ⟨c,cp,classes⟩ := singularPolarClasses_of_rankBound K 10 5 (by decide) (3/2) D ε
    (by norm_num) unit ep
  obtain ⟨a,ap,cut⟩ := onCubicRankEight_lowHessianBox K 10
  obtain ⟨g,gp,polarCut⟩ := cubicQuadric_zeroBox K 10
  refine ⟨s+(a+g+c),by positivity,?_⟩
  intro F S B geo eff normal two coeff free dim sing price hit
  have one : 1≤B := by linarith
  have scale := Real.rpow_nonneg (show 0≤B by linarith) ((10:ℝ)-2+ε)
  by_cases whole : ∃ H, invariantSection F H S
  · obtain ⟨H,inv⟩ := whole
    have fits : planeHeight S≤D*B^((finrank K S:ℝ)/2) := price.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one (by rw [dim];norm_num)) (zero_le_one.trans unit))
    exact (sectionBound F H S B geo normal two coeff free inv (by omega) fits
      (fun x u v hu hv ↦ singularSubspace_secondDifference geo.1 sing x u v hu hv)).weaken
      (mul_le_mul_of_nonneg_right (by linarith) scale)
  obtain ⟨d,nonzero,common⟩ := largeInvariant_commonDirection geo.1 eff S dim whole
  let Z := {p∈zeroBox F B | 8≤(hessian F p).rank ∧ eval p (polar F d)≠0}
  have box : Z⊆zeroBox F B := fun _ hp ↦ hp.1
  have proper : S ≠ ⊤ := fun eq ↦ by rw [eq,finrank_top,finrank_fin_fun] at dim;omega
  have count := classes F S B Z box geo normal two coeff free (by omega) sing
    (by convert price using 2 <;> norm_num) (by
      intro p hp P low alt
      obtain ⟨H,inv⟩ := lowPolarFibre_invariant geo.1 eff.le S proper sing Z
        (fun _ hz ↦ hz.1.2) p hp hp.2.1 low alt
      have sub : P≤S := Submodule.span_le.mpr (by
        rintro _ ⟨x,⟨_,eq⟩,rfl⟩
        exact (Submodule.Quotient.mk_eq_zero S).mp ((map_sub S.mkQ x p).trans (sub_eq_zero.mpr eq)))
      have cap : finrank K P < 4 := by
        by_contra! big
        have dir := common P sub big ⟨H,inv⟩
        let A := (aeval (R:=K) p).toLinearMap.comp (Fintype.linearCombination K fun i ↦ pderiv i F)
        have zeros : P≤A.ker := Submodule.span_le.mpr (by
          rintro _ ⟨x,mem,rfl⟩
          have difference : x-p∈P := Submodule.subset_span ⟨x,mem,rfl⟩
          exact smallRadical_actualPolar geo.1 mem.1.1.2 hp.1.2 (sing (sub difference)))
        exact hp.2.2 (zeros dir)
      exact ⟨by rw [show 2*(3/2:ℝ)=3 by norm_num]; exact_mod_cast (show finrank K P≤3 by omega),
        fun _ ↦ ⟨H,inv⟩⟩)
  have grow := Real.rpow_le_rpow_of_exponent_le one (le_add_of_nonneg_right (a:=(10:ℝ)-2) ep.le)
  have aBound := (cut F B geo hit two).weaken (mul_le_mul_of_nonneg_left grow ap.le)
  have gBound := (polarCut F _ B geo (cubicPolar_homogeneous geo.1 d) nonzero one).weaken
    (mul_le_mul_of_nonneg_left grow gp.le)
  have all := ((aBound.union gBound).union count).subset (S:=zeroBox F B) (fun p hp ↦ by
    by_cases high : 8≤(hessian F p).rank
    · by_cases vanish : eval p (polar F d)=0
      · exact Or.inl (Or.inr ⟨hp,vanish⟩)
      exact Or.inr ⟨hp,high,vanish⟩
    exact Or.inl (Or.inl ⟨hp,by omega⟩))
  norm_num only [Nat.cast_ofNat] at all
  rw [←add_mul,←add_mul] at all
  have bound := mul_le_mul_of_nonneg_right (show a+g+c≤s+(a+g+c) by linarith) scale
  exact all.weaken (by convert bound using 2 <;> norm_num)

theorem fiveSingleLine_ten_fiveSpaceProjective (K : Type) [Field K] [NumberField K] (D : ℝ)
  (unit : 1≤D) :
    ∃ M≥(1:ℝ), withEpsilon K 10 (fun F B ↦ fiveSingleLineFiniteLevels F ∧ coeffHeight F≤B ∧
      shortFree F (M*B) ∧ ∃ S : Submodule K (Vec K 10), finrank K S=5 ∧ (S:Set _)⊆singularCone F ∧
        planeHeight S≤D*B^(3/2:ℝ)) := by
  let I := LinearEquiv.refl K (Vec K 10)
  obtain ⟨R,unitR,project⟩ := projectiveBoxInCoordinates I
  refine ⟨R,unitR,fun ε ep ↦ ?_⟩
  obtain ⟨C,pos,count⟩ := singularFiveSpace_ten_rankEightBox K D ε unit ep
  have rp := zero_lt_one.trans_le unitR
  refine ⟨C*R^((10:ℝ)-2+ε),by positivity,?_⟩
  rintro F geo B two ⟨model,coeff,free,S,dim,sing,height⟩
  have bp : 0<B := by linarith
  have grow : B≤R*B := le_mul_of_one_le_left bp.le unitR
  obtain ⟨i,di,hi⟩ := singleLineSmallFibres_singularCodim (f:=5) model
  have normal : ¬singularCodim F 1 := by
    rintro ⟨j,dj,hj⟩
    have eq : i=j := by exact_mod_cast di.symm.trans dj
    omega
  obtain ⟨N,form,_,finite,_⟩ := model
  have raw := count F S (R*B) geo (genericallyFiniteNormal_effective geo.1 N form finite) normal
    (two.trans grow)
    (coeff.trans grow) free dim sing
      (height.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow bp.le grow
      (by norm_num)) (zero_le_one.trans unit))) (N.genericallyFinite_sectionHessian
        (geo.1.map _) form finite 0)
  have points := project F geo.1 B (by linarith)
  rw [show linearPullback I.toLinearMap F = F from MvPolynomial.funext fun x ↦
    eval_linearPullback _ x F] at points
  exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr points).trans
    (raw.2.trans_eq (by rw [Real.mul_rpow rp.le bp.le,←mul_assoc]; norm_num only [Nat.cast_ofNat]))⟩

end DimensionGrowth
