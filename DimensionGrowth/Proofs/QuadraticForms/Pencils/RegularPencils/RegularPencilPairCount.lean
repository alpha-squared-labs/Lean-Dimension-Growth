/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilSplitImages
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceDescendedRadicalCount
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPolarImages
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankTwo
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! Eight effective variables and two active radical directions in the regular quotient count in
eight effective variables. Outside at most three fixed proper quadratic cuts, every nonvertex
difference has either an irreducible polar or two distinct rational factor hyperplanes. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem regularPencil_pairBox_of_injectiveSubsets (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (large : 10≤n) (D I η : ℝ) (one : 1≤D) (pI : 0<I) (pos : 0<η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (S A : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → effective F=8 → 2≤B → shortFree F B → coeffHeight F≤D*B^D →
      finrank K S+2=n → (∀ x∈S, eval x F=0) → (∀ v∉S, ∃ x∈S, eval x (polar F v)≠0) →
      A≤pencilTangentRadical F S → kernelSpace F≤A → finrank K A+6=n →
      (∀ T⊆zeroBox F B, T.InjOn A.mkQ → CardBound T (I*B^((n:ℝ)-2+η))) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η)) := by
  classical
  obtain ⟨q,hq,sectionCount⟩ := cubicQuadric_zeroBox K n
  obtain ⟨d,hd,nonsplit⟩ := smallRadical_nonsplitPolarImage lattice K n η pos
  obtain ⟨s,_,split⟩ := pencilRadical_splitImage lattice flag K n (by omega) D η one pos
  let c := max d s
  obtain ⟨g,hg,sum⟩ := shortPolarClassDifferences_of_injectiveSubsets lattice K n I c η pI
    (hd.trans_le (le_max_left ..))
  refine ⟨3*q+g,by positivity,?_⟩
  intro F S A B geo eff big free coeff sd van detect radical vertexA ad reps
  have singular : (A : Set _)⊆singularCone F := by
    intro x hx
    obtain ⟨xs,hh⟩ := (mem_pencilTangentRadical ..).mp (radical hx)
    exact (cubicHessian_self_zero_iff geo.1 x).mp (hh x xs)
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have two : directionalRank F A=2 := by
    have rk := smallRadical_polarRank F A vertexA
    have dims : effective F+finrank K (kernelSpace F)=n := by
      rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq]
      exact (vertex_kernel_rank F).2
    omega
  obtain ⟨E,card,good,members⟩ := smallRadical_minorQuadrics geo.1 A (by decide : 0<2) two
    (eightVariableRadical_rankTwoMember geo.1 eff A ad)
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
      obtain ⟨a,b,na,nb,factor,_⟩ := rankTwoQuadric_distinctFactors (cubicPolar_homogeneous geo.1 h) nv irr high
      have counted := split F S A h a b B geo.1 big coeff sd van detect radical hh nv short high na nb factor
      exact (counted.subset (S:=U.mkQ '' {x∈X | eval x (polar F h)=0})
        (Set.image_mono (fun _ hx ↦ ⟨hx.1.1,hx.2⟩))).weaken (weight (le_max_right ..))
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

/-- At height O(B²) the original quotient lattice supplies the transversal bound. -/
theorem regularPencil_smallPairBox (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (large : 10≤n) (D η : ℝ) (one : 1≤D) (pos : 0<η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (S A : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → effective F=8 → 2≤B → shortFree F B → coeffHeight F≤D*B^D →
      finrank K S+2=n → (∀ x∈S, eval x F=0) → (∀ v∉S, ∃ x∈S, eval x (polar F v)≠0) →
      A≤pencilTangentRadical F S → kernelSpace F≤A → finrank K A+6=n → planeHeight A≤D*B^2 →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨I,pI,representatives⟩ := smallRadical_boundedHeightRepresentatives K n 6 large D η one pos
  obtain ⟨C,hC,count⟩ := regularPencil_pairBox_of_injectiveSubsets lattice flag K n large D I η one pI pos
  refine ⟨C,hC,?_⟩
  intro F S A B geo eff big free coeff sd van detect rad vertexA ad height
  apply count F S A B geo eff big free coeff sd van detect rad vertexA ad
  intro T within inj
  exact representatives A B ad (by linarith) height T (fun _ hx ↦ (within hx).1) inj

/-- Projective transfer over the fixed number field. The dilation for
short-freeness is chosen once, before the pencil or height is given. -/
theorem regularPencil_smallPairCount (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (large : 10≤n) (D : ℝ) (one : 1≤D) :
    ∃ M≥(1:ℝ), withEpsilon K n (fun F B ↦ effective F=8 ∧ coeffHeight F≤B^(19/25:ℝ) ∧
      shortFree F (M*B) ∧ ∃ S A : Submodule K (Vec K n), finrank K S+2=n ∧ (∀ x∈S, eval x F=0) ∧
      (∀ v∉S, ∃ x∈S, eval x (polar F v)≠0) ∧ A≤pencilTangentRadical F S ∧
      kernelSpace F≤A ∧ finrank K A+6=n ∧ planeHeight A≤D*B^2) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let coord := LinearEquiv.refl K (Vec K n)
  obtain ⟨M,hm,transfer⟩ := projectiveBoxInCoordinates coord
  have mp := zero_lt_one.trans_le hm
  refine ⟨M,hm,?_⟩
  intro η pos
  obtain ⟨c,hc,count⟩ := regularPencil_smallPairBox lattice flag K n large D η one pos
  refine ⟨c*M^((n:ℝ)-2+η),by positivity,?_⟩
  rintro F geo B big ⟨eff,low,free,S,A,sd,van,detect,rad,vA,ad,ht⟩
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have scale : B≤M*B := le_mul_of_one_le_left bp.le hm
  have coeff : coeffHeight F≤D*(M*B)^D := calc
    _ ≤ B^(19/25:ℝ) := low
    _ ≤ B^D := Real.rpow_le_rpow_of_exponent_le bo (by linarith)
    _ ≤ (M*B)^D := Real.rpow_le_rpow bp.le scale (zero_le_one.trans one)
    _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg (mul_nonneg mp.le bp.le) _) one
  have counted := count F S A (M*B) geo eff (big.trans scale) free coeff sd van detect rad vA ad
    (ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp.le scale 2) (zero_le_one.trans one)))
  have projective := transfer F geo.1 B bo
  rw [show linearPullback coord.toLinearMap F=F from MvPolynomial.funext (fun x ↦ eval_linearPullback _ x F)] at projective
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr projective).trans (counted.2.trans_eq ?_)⟩
  rw [Real.mul_rpow mp.le bp.le,mul_assoc]

end DimensionGrowth
