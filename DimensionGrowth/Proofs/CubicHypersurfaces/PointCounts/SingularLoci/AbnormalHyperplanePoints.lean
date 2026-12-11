/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalInitialSections
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMaximalSpaces
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalHyperplaneCertificate
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBadHyperplanes
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SectionSurfacePoints
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.Quadrics
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! The first normal of the minimum flag in the short-section counts for cubic fivefolds and
sixfolds. The linear components of all abnormal hyperplanes are paid for once on the ambient
cubic. Only the nonlinear components require the preceding dimension bound. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- In m+1 coordinates the abnormal rational hyperplanes of relative
Plücker height at most R number O(R^m), uniformly in the cubic. -/
theorem abnormalHyperplanes_count (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 3 ≤ m) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)), F.IsHomogeneous 3 → geometric F ≠ 0 →
      dimAtMost (singularCone (geometric F)) (m+1-3:ℕ) → ∀ R ≥ (1:ℝ),
      CardBound {U : Submodule K (Vec K (m+1)) | finrank K U = m ∧ planeHeight U ≤ R ∧
        ¬normalInitialSection F U m} (C*R^m) := by
  obtain ⟨d,certificate⟩ := normalHyperplane_certificate (m+1) (by omega)
  obtain ⟨C,hC,count⟩ := certifiedHyperplanes_count K m d
  refine ⟨C,hC,?_⟩
  intro F hom nz small
  obtain ⟨Q,nq,deg,test⟩ := certificate (Alg K) (geometric F) (hom.map _) nz small
  apply count Q nq deg
  intro a na bad
  by_contra good
  obtain ⟨T,inside,smooth⟩ := test _ good
  have rank := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr na)
  rw [finrank_fin_fun] at rank
  exact bad (normalInitial_of_smoothTernary hom (Nat.succ.inj rank) T ((normalKernel_baseChange na).symm ▸ inside) smooth)

theorem cubicSection_componentEstimates {K : Type} [Field K] [NumberField K] {N t : ℕ}
    {η : ℝ} (hη : 0 < η) (cubics : varietyEstimate K N 3 (· = t) η) :
    ∀ δ, 2 ≤ δ → δ ≤ 3 → varietyEstimate K N δ (· = t) η := by
  intro δ lo hi
  rcases (show δ = 2 ∨ δ = 3 by omega) with rfl | rfl
  · obtain ⟨u,hu,quad⟩ := degreeTwoDimensionGrowth K N hη
    exact ⟨u,hu,fun I d h deg _ ↦ quad I d h deg⟩
  · exact cubics

/-- First-parent exceptions at R = A B^(1/(t+2)). The nonlinear
component bound is required only for cubics of dimension t; quadrics
and intersections of non-descended components have their own estimates. -/
theorem abnormalHyperplanePoints_at_cutoff (K : Type) [Field K] [NumberField K] (t : ℕ) (ht : 1 ≤ t)
    {η : ℝ} (hη : 0 < η) (cubics : varietyEstimate K (t+2) 3 (· = t) η) :
    abnormalInitialEstimate K (t+2) 1 (t+2) η := by
  obtain ⟨a,ha,planes⟩ := normalCubic_codimTwoPointCount K t
  obtain ⟨b,hb,hypers⟩ := abnormalHyperplanes_count K (t+2) (by omega)
  obtain ⟨c,hc,components⟩ := sectionOffLinearComponents_height_count K t η hη (cubicSection_componentEstimates hη cubics)
  intro A hA
  refine ⟨a+b*A^(t+2)*c,by positivity,?_⟩
  intro F B geo normal eff hB
  let G := geometric F
  have unit : 1 ≤ B := by linarith
  have pos := zero_lt_one.trans_le unit
  obtain ⟨cod,posCod,hcod⟩ := cubic_singularCodim_exists geo
  have nc : cod ≠ 1 := fun eq ↦ normal (eq ▸ hcod)
  obtain ⟨e,dim,rel⟩ := hcod
  have small : dimAtMost (singularCone G) t := Or.inr ⟨e,dim,by omega⟩
  have rank : 4 ≤ effective G := by rw [show effective G = effective F from effective_baseChange (E := Alg K) F]; omega
  let R := A*B^((1:ℝ)/(t+2:ℕ))
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow unit (by positivity))
  let family := {U : Submodule K (Vec K (t+3)) | finrank K U = t+2 ∧ planeHeight U ≤ R ∧
    ¬normalInitialSection F U (t+2)}
  let parts (U : family) := atHeight (sectionOffLinearComponents K G (baseSpace U.val) t) B
  have each (U : family) : CardBound (parts U) (c*B^((t:ℝ)+η)) := by
    have dimU := (baseSpace_finrank U.val).trans U.property.1
    exact components G _ (geo.1.map _) dimU (irreducibleCubic_properHyperplane G (geo.1.map _) geo.2 _ dimU) B hB
  have number : CardBound family (b*R^(t+2)) :=
    hypers F geo.1 geo.2.ne_zero (by simpa using small) R hR
  have allParts := cardBound_of_set_cover number (⋃ U, parts U) parts
    (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity) each
  have power : R^(t+2) = A^(t+2)*B := by
    rw [show R = _ from rfl,mul_pow,← Real.rpow_natCast (B^_),← Real.rpow_mul pos.le,
      one_div_mul_cancel (by positivity : ((t+2:ℕ):ℝ) ≠ 0),Real.rpow_one]
  have exp : ((t+2:ℕ):ℝ)-1+η = ((t:ℝ)+η)+1 := by push_cast; ring
  have budget : b*R^(t+2)*(c*B^((t:ℝ)+η)) = (b*A^(t+2)*c)*B^(((t+2:ℕ):ℝ)-1+η) := by
    rw [power,exp,Real.rpow_add pos ((t:ℝ)+η) 1,Real.rpow_one]; ring
  have linear := (planes G (geo.1.map _) geo.2 rank small B unit).weaken
    (show a*B^(t+1) ≤ a*B^(((t+2:ℕ):ℝ)-1+η) by
      rw [← Real.rpow_natCast,exp]; gcongr; push_cast; linarith)
  rw [add_mul]
  apply (linear.union (allParts.weaken budget.le)).subset
  rintro p ⟨hp,U,dimU,cap,onU,bad⟩
  let x := extendVec (algebraMap K (Alg K)) p.rep
  by_cases onLinear : ∃ W ∈ cubicCodimTwoSpaces G, x ∈ W
  · exact Or.inl ⟨onLinear,hp.2⟩
  · let u : family := ⟨U,dimU,by simpa only [R,Nat.cast_one] using cap,bad⟩
    have van : eval x G = 0 := (MvPolynomial.map_eval _ p.rep F).symm.trans
      ((congrArg (algebraMap K (Alg K)) (show eval p.rep F = 0 from hp.1)).trans (map_zero _))
    exact Or.inr (Set.mem_iUnion.mpr ⟨u,⟨Submodule.subset_span ⟨_,onU,rfl⟩,van,
      fun W h mem ↦ onLinear ⟨W,⟨h.1,h.2.2⟩,mem⟩⟩,hp.2⟩)

end DimensionGrowth
