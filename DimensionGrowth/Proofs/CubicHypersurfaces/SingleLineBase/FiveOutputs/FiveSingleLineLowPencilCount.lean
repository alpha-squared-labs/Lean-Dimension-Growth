/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLinePencilTrace
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFinitePolarCuts
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilSplitImages
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitPolarCount
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRankTwoMembers
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicFreeLinearFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.IndependentInvariantDirections
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibility
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyDisplacements
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankTwo
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! Original-field counting for an everywhere low-rank pencil on a
four-dimensional singular space. Both split factors, the contained
trace, and each irreducible polar are treated over the original field. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem fourSpaceLowPencil_box (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 9≤n) (D η : ℝ)
    (one : 1≤D) (pos : 0<η) : ∃ C>(0:ℝ),∀ (F : Poly K n) (A : Submodule K (Vec K n)) (B : ℝ),
    geoForm 3 F → singularCodim F 3 → n≤effective F+2 → 2≤B → coeffHeight F≤B → shortFree F B →
    finrank K A=4 → planeHeight A≤D*B^(2:ℝ) → (A:Set _)⊆singularCone F → directionalRank F A=2 →
    (∀ h∈A,effective (polar F h)≤2) → CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η)) := by
  classical
  obtain ⟨q,hq,sectionCount⟩ := cubicQuadric_zeroBox K n
  obtain ⟨d,hd,nonsplit⟩ := smallRadical_nonsplitPolarImage latticeMinima K n η pos
  obtain ⟨p,_,properCount⟩ := smallRadical_splitPolarProperImage latticeMinima divisibilityOnFlag K n (by omega) D η one pos
  obtain ⟨s,_,split⟩ := pencilRadical_splitImage latticeMinima divisibilityOnFlag K n (by omega) D η one pos
  obtain ⟨e,ep,whole⟩ := linearSection_pair_zeroBox K n hn D η one pos
  obtain ⟨a,ap,classes⟩ := smallRadical_quotientClasses K n (n-4)
  let c := max d (max p s)
  let I := a*D
  have ip : 0<I := mul_pos ap (zero_lt_one.trans_le one)
  obtain ⟨g,hg,sum⟩ := shortPolarClassDifferences_of_injectiveSubsets latticeMinima K n I c η ip (hd.trans_le (le_max_left ..))
  refine ⟨max e (3*q+g),ep.trans_le (le_max_left ..),?_⟩
  intro F A B geo cod eff big coeff free ad price singular two low
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have coeffD : coeffHeight F≤D*B^D := coeff.trans (((Real.rpow_one B).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le bo one)).trans (le_mul_of_one_le_left (Real.rpow_nonneg bp.le _) one))
  by_cases notInvariant : ∃ H,invariantSection F H A
  · obtain ⟨H,inv⟩ := notInvariant
    have normal : ¬singularCodim F 1 := fun ⟨r,hr,dr⟩ ↦ by
      obtain ⟨s,hs,ds⟩ := cod
      have eq : r=s := by exact_mod_cast hr.symm.trans hs
      omega
    have result := whole F H A B geo normal big coeff free inv (by omega)
      (by rw [ad];norm_num at price ⊢;exact price) (fun x u v hu hv ↦ singularSubspace_secondDifference geo.1 singular x u v hu hv)
    exact result.weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg bp.le _))
  apply CardBound.weaken (a:=(3*q+g)*B^((n:ℝ)-2+η)) _ (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _))
  have reps (T : Set (Vec K n)) (sub : T⊆zeroBox F B) (inj : T.InjOn A.mkQ) : CardBound T (I*B^((n:ℝ)-2+η)) := by
    have proj := classes A B (by omega) bo
    have into : Set.MapsTo A.mkQ T (A.mkQ '' integralBox K n B) := fun x hx ↦ Set.mem_image_of_mem _ (sub hx).1
    refine ⟨Set.Finite.of_injOn into inj proj.1,(Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ into inj proj.1)).trans (proj.2.trans ?_)⟩
    have size : ((n-4:ℕ):ℝ)=(n:ℝ)-4 := by rw [Nat.cast_sub (by omega : 4≤n)];norm_num
    calc a*planeHeight A*B^(n-4) ≤ a*(D*B^(2:ℝ))*B^(n-4) := by gcongr
         _ = I*B^((n:ℝ)-2) := by rw [←Real.rpow_natCast B (n-4),size,show (n:ℝ)-2=2+(n-4) by ring,Real.rpow_add bp];dsimp [I];ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo (by linarith)) ip.le
  obtain ⟨v,hv,rk⟩ := normalFlag_radical_rankTwo geo.1 A (by omega)
  rw [← cubicHessianMap_apply geo.1] at rk
  obtain ⟨E,card,good,members⟩ := smallRadical_minorQuadrics geo.1 A (by decide : 0<2) two
    ⟨v,hv,(quadricHessian_rank_effective (cubicPolar_homogeneous geo.1 v)) ▸ rk⟩
  let bad := {x∈zeroBox F B | ∃ e∈E, eval x e=0}
  let X := {x∈zeroBox F B | ∀ e∈E, eval x e≠0}
  have cuts : CardBound bad (3*(q*B^((n:ℝ)-2))) := by
    apply cardBound_of_set_cover (I:=(E : Set (Poly K n))) (a:=3)
      ⟨E.finite_toSet,by rw [Set.ncard_coe_finset]; exact_mod_cast card⟩ bad
      (fun e ↦ {x∈zeroBox F B | eval x e.val=0})
    · rintro x ⟨hx,e,he,h⟩
      exact ⟨⟨e,he⟩,hx,h⟩
    · positivity
    · intro e
      exact sectionCount F e.val B geo (good _ e.property).1 (good _ e.property).2 bo
  let U := integralBoxSpan A ((2:ℝ)^finrank ℚ K*B)
  have rest : CardBound X (g*B^((n:ℝ)-2+η)) := by
    apply sum F A A B X (fun h ↦ h∉vertex F) geo.1 bo free singular le_rfl (fun _ hx ↦ hx.1)
      (fun T within inj ↦ reps T (fun _ hx ↦ (within hx).1) inj) (fun _ _ _ _ ha nv ↦ ⟨ha,nv⟩)
    intro h hh short nv
    have weight {t : ℝ} (le : t≤c) : t*planeHeight U*B^((n:ℝ)-finrank K U-2+η)≤
        c*planeHeight U*B^((n:ℝ)-finrank K U-2+η) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right le (Height.mulHeight_pos _).le) (Real.rpow_nonneg bp.le _)
    rcases members h hh nv with high | ⟨e,he,scalar,nz,eq⟩
    · by_cases irr : Irreducible (polar F h)
      · exact (nonsplit F A U B X h geo.1 singular (integralBoxSpan_le ..) hh irr big (fun _ hx ↦ hx.1.1)).weaken
          (weight (le_max_left ..))
      obtain ⟨a,b,na,nb,factor,diff⟩ := rankTwoQuadric_distinctFactors (cubicPolar_homogeneous geo.1 h) nv irr high
      let W := (dotProductEquiv K _ a).ker ⊓ (dotProductEquiv K _ b).ker
      have mx (u : Vec K n) (hu : u∈A) : effective (polar F u)≤effective (polar F h) := (low u hu).trans high
      by_cases proper : ∃ p∈W,eval p F≠0
      · have counted := properCount F A h a b B geo.1 big coeffD singular hh short nv factor na nb mx diff proper
        exact (counted.subset (S:=U.mkQ '' {x∈X | eval x (polar F h)=0})
          (Set.image_mono (fun _ hx ↦ ⟨hx.1.1,hx.2⟩))).weaken (weight ((le_max_left ..).trans (le_max_right ..)))
      obtain ⟨wd,alt⟩ := smallRankSplit_traceAlternative geo.1 A singular low hh high a b na nb factor diff
      have radical := alt.resolve_left notInvariant
      push Not at proper
      have det := singularCodimThree_detectsTransversals geo cod W wd proper
      have counted := split F W A h a b B geo.1 big coeffD wd proper det radical hh nv short high na nb factor
      exact (counted.subset (S:=U.mkQ '' {x∈X | eval x (polar F h)=0})
        (Set.image_mono (fun _ hx ↦ ⟨hx.1.1,hx.2⟩))).weaken (weight ((le_max_right ..).trans (le_max_right ..)))
    · have empty : {x∈X | eval x (polar F h)=0}=∅ := Set.eq_empty_iff_forall_notMem.mpr (by
        rintro x ⟨hx,z⟩
        rw [eq,smul_eq_C_mul,map_mul,eval_C] at z
        exact hx.2 e he ((mul_eq_zero.mp z).resolve_left nz))
      rw [empty,Set.image_empty]
      refine ⟨Set.finite_empty,?_⟩
      rw [Set.ncard_empty,Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (hd.le.trans (le_max_left ..)) (Height.mulHeight_pos _).le)
        (Real.rpow_nonneg bp.le _)
  have total := (cuts.union rest).subset (S:=zeroBox F B) (by
    intro x hx
    by_cases badx : ∃ e∈E, eval x e=0
    · exact Or.inl ⟨hx,badx⟩
    · exact Or.inr ⟨hx,fun e he z ↦ badx ⟨e,he,z⟩⟩)
  apply total.weaken
  have compare := Real.rpow_le_rpow_of_exponent_le bo (show (n:ℝ)-2≤n-2+η by linarith)
  calc
    _ ≤ 3*(q*B^((n:ℝ)-2+η))+g*B^((n:ℝ)-2+η) := by gcongr
    _ = _ := by ring

/-- The original four-space may have relative Plücker height as large as
a constant times B². All members of the two-dimensional polar space
may split, and their factor hyperplanes may vary with the direction. -/
theorem fourSpaceLowPencil_projective (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 9≤n)
    (D : ℝ) (unit : 1≤D) : ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ singularCodim F 3 ∧ n≤effective F+2 ∧
      coeffHeight F≤B ∧ shortFree F (M*B) ∧ ∃ S : Submodule K (Vec K n),finrank K S=4 ∧
        planeHeight S≤D*B^(2:ℝ) ∧ (S:Set _)⊆singularCone F ∧ directionalRank F S=2 ∧
        ∀ h∈S,effective (polar F h)≤2) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let I := LinearEquiv.refl K (Vec K n)
  obtain ⟨M,mu,project⟩ := projectiveBoxInCoordinates I
  refine ⟨M,mu,fun ε pos ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := fourSpaceLowPencil_box K n hn D ε unit pos
  have mp := zero_lt_one.trans_le mu
  refine ⟨C*M^((n:ℝ)-2+ε),mul_pos cp (Real.rpow_pos_of_pos mp _),?_⟩
  rintro F geo B two ⟨cod,eff,coeff,free,U,dim,price,sing,rk,low⟩
  have bp : 0<B := by linarith
  have grow := le_mul_of_one_le_left bp.le mu
  have raw := count F U (M*B) geo cod eff (two.trans grow) (coeff.trans grow) free dim
    (price.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow bp.le grow (by norm_num)) (zero_le_one.trans unit))) sing rk low
  have points := project F geo.1 B (by linarith)
  rw [show linearPullback I.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at points
  exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr points).trans (raw.2.trans_eq (by rw [Real.mul_rpow mp.le bp.le,←mul_assoc]))⟩

end DimensionGrowth
