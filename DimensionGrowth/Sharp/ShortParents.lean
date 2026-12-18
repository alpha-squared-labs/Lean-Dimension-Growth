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

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalHyperplanePoints
public import DimensionGrowth.Sharp.ShortFlags
public import DimensionGrowth.Sharp.CubicFourfold
import Mathlib.Tactic

/-! Integral abnormal parents use the previous endpoint. Nonintegral
parents use a smaller family. Adapted from AbnormalHyperplanePoints. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.SharpSections

theorem integralParents (K : Type) [Field K] [NumberField K] (n t : ℕ)
    (base : sharpHypersurfaceAt K t 3) :
    ∃ C > (0:ℝ), ∀ F : Poly K n, F.IsHomogeneous 3 → ∀ U : Submodule K (Vec K n),
      finrank K U = t+2 → ¬SharpPencil.bad F 3 U → ∀ B ≥ (2:ℝ),
      CardBound (atHeight (hypersurface F ∩ linearPoints U) B) (C*B^t) := by
  obtain ⟨c,hc,frames⟩ := minimumFrame_sectionTransfer K n (t+2) (by omega)
  obtain ⟨a,ha,count⟩ := base
  refine ⟨a*(c+1)^t,by positivity,?_⟩
  intro F hom U dim good B hb
  have bp : 0 < B := by linarith
  obtain ⟨w,_,pass⟩ := frames U dim
  have im : (frameEmbedding w).range = U := by
    rw [frameEmbedding,LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr w.equivFun.symm.surjective),Submodule.range_subtype]
  have integral : geoForm 3 (linearPullback (frameEmbedding w) F) :=
    Classical.byContradiction fun h ↦ good ⟨_,_,im,h⟩
  have le : c*B/relMinimum U 1 ≤ (c+1)*B :=
    (div_le_self (by positivity) (relMinimum_one_le U le_rfl (by omega))).trans (by gcongr; linarith)
  have big : 2 ≤ (c+1)*B := hb.trans (le_mul_of_one_le_left bp.le (by linarith))
  have cover := count _ integral _ big
  rw [mul_pow,←mul_assoc] at cover
  have on := pass F 3 hom Set.univ B _ (cover.subset (fun x h ↦ ⟨h.1.1,h.2.trans le⟩))
  exact on.subset (fun x h ↦ ⟨⟨h.1.1,h.1.2,Set.mem_univ _⟩,h.2⟩)

theorem parents (K : Type) [Field K] [NumberField K] (t : ℕ) (ht : 4 ≤ t)
    (base : sharpHypersurfaceAt K t 3) : abnormalInitialEstimate K (t+2) 1 (t+2) 0 := by
  have cubics : varietyEstimate K (t+2) 3 (· = t) (1/2) := by
    obtain ⟨v,hv,est⟩ := sharpTransferAt K (t+2) t 3 (by decide) base
    refine ⟨v,hv,fun I d h deg hd B hb ↦ (est I d h deg hd B hb).weaken ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hv.le
  obtain ⟨e,he,proper⟩ := integralParents K (t+3) t base
  obtain ⟨f,hf,rare⟩ := Result.sharpBadHyperplanes K (t+2) 3 (by omega) (by decide)
  obtain ⟨a,ha,planes⟩ := normalCubic_codimTwoPointCount K t
  obtain ⟨b,hb,hypers⟩ := abnormalHyperplanes_count K (t+2) (by omega)
  obtain ⟨c,hc,components⟩ := sectionOffLinearComponents_height_count K t (1/2) (by norm_num)
    (cubicSection_componentEstimates (by norm_num) cubics)
  intro A hA
  refine ⟨a+b*A^(t+2)*e+f*A^3*c,by positivity,?_⟩
  intro F B geo normal eff hB
  let G := geometric F
  have unit : 1 ≤ B := by linarith
  have pos := zero_lt_one.trans_le unit
  obtain ⟨cod,posCod,hcod⟩ := cubic_singularCodim_exists geo
  have nc : cod ≠ 1 := fun eq ↦ normal (eq ▸ hcod)
  obtain ⟨j,dim,rel⟩ := hcod
  have small : dimAtMost (singularCone G) t := Or.inr ⟨j,dim,by omega⟩
  have rank : 4 ≤ effective G := by rw [show effective G = effective F from effective_baseChange (E := Alg K) F]; omega
  let R := A*B^((1:ℝ)/(t+2:ℕ))
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow unit (by positivity))
  let family := {U : Submodule K (Vec K (t+3)) | finrank K U = t+2 ∧ planeHeight U ≤ R ∧
    ¬normalInitialSection F U (t+2)}
  let main := {U ∈ family | ¬SharpPencil.bad F 3 U}
  let rest := {U ∈ family | SharpPencil.bad F 3 U}
  let good (U : main) := atHeight (hypersurface F ∩ linearPoints U.val) B
  let parts (U : rest) := atHeight (sectionOffLinearComponents K G (baseSpace U.val) t) B
  have each (U : rest) : CardBound (parts U) (c*B^((t:ℝ)+1/2)) := by
    have dimU := (baseSpace_finrank U.val).trans U.property.1.1
    exact components G _ (geo.1.map _) dimU (irreducibleCubic_properHyperplane G (geo.1.map _) geo.2 _ dimU) B hB
  have number : CardBound family (b*R^(t+2)) :=
    hypers F geo.1 geo.2.ne_zero (by simpa using small) R hR
  have smaller : CardBound rest (f*R^3) :=
    (rare F geo R hR).subset (fun _ h ↦ ⟨h.1.1,h.1.2.1,h.2⟩)
  have allParts := cardBound_of_set_cover smaller (⋃ U, parts U) parts
    (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity) each
  have goodParts := cardBound_of_set_cover (number.subset (show main ⊆ family from fun _ h ↦ h.1)) (⋃ U, good U) good
    (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity : 0 ≤ e*B^t)
    (fun U ↦ proper F geo.1 U.val U.property.1.1 U.property.2 B hB)
  have power : R^(t+2) = A^(t+2)*B := by
    rw [show R = _ from rfl,mul_pow,← Real.rpow_natCast (B^_),← Real.rpow_mul pos.le,
      one_div_mul_cancel (by positivity : ((t+2:ℕ):ℝ) ≠ 0),Real.rpow_one]
  have few : R^3 ≤ A^3*B^(1/2:ℝ) := by
    rw [show R = _ from rfl,mul_pow,←Real.rpow_mul_natCast pos.le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le unit
    have lower : (6:ℝ) ≤ t+2 := by exact_mod_cast (show 6 ≤ t+2 by omega)
    push_cast
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have budget : f*R^3*(c*B^((t:ℝ)+1/2)) ≤ f*A^3*c*B^(t+1) := calc
    _ ≤ f*(A^3*B^(1/2:ℝ))*(c*B^((t:ℝ)+1/2)) := by gcongr
    _ = _ := by
      rw [←Real.rpow_natCast B (t+1),show ((t+1:ℕ):ℝ) = 1/2+((t:ℝ)+1/2) by push_cast;ring,
        Real.rpow_add pos (1/2)]
      ring
  have linear := planes G (geo.1.map _) geo.2 rank small B unit
  rw [show ((t+2:ℕ):ℝ)-1+0 = ((t+1:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast,add_mul,add_mul]
  have big : b*R^(t+2)*(e*B^t) = b*A^(t+2)*e*B^(t+1) := by rw [power,pow_succ B]; ring
  apply ((linear.union (goodParts.weaken big.le)).union (allParts.weaken budget)).subset
  rintro p ⟨hp,U,dimU,cap,onU,bad⟩
  have mem : U ∈ family := ⟨dimU,by simpa only [R,Nat.cast_one] using cap,bad⟩
  by_cases reducible : SharpPencil.bad F 3 U
  case neg => exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨U,mem,reducible⟩,⟨hp.1,onU⟩,hp.2⟩))
  let x := extendVec (algebraMap K (Alg K)) p.rep
  by_cases onLinear : ∃ W ∈ cubicCodimTwoSpaces G, x ∈ W
  · exact Or.inl (Or.inl ⟨onLinear,hp.2⟩)
  · let u : rest := ⟨U,mem,reducible⟩
    have van : eval x G = 0 := (MvPolynomial.map_eval _ p.rep F).symm.trans
      ((congrArg (algebraMap K (Alg K)) (show eval p.rep F = 0 from hp.1)).trans (map_zero _))
    exact Or.inr (Set.mem_iUnion.mpr ⟨u,⟨Submodule.subset_span ⟨_,onU,rfl⟩,van,
      fun W h mem ↦ onLinear ⟨W,⟨h.1,h.2.2⟩,mem⟩⟩,hp.2⟩)

end DimensionGrowth.SharpSections
