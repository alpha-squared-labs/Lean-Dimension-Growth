/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalRankSixCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalHyperplanePoints
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SectionSurfacePoints
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionPlanePoints
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMaximalSpaces

/-! Original points on the abnormal rank-six parents. The remaining
linear contribution is the union of the rational four-spaces of height
at most B in the original cubic, with each point counted once. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def shortLinearComponentPoints {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (t : ℕ) (R : ℝ) : Set (Point K n) :=
  {p | ∃ W : Submodule K (Vec K n), finrank K W = t+1 ∧ planeHeight W ≤ R ∧
    (∀ z ∈ baseSpace W, eval z (geometric F) = 0) ∧ p.rep ∈ W}

theorem abnormalRankSix_exceptShortFourSpaces (four : Claim.cubicFourfolds)
    (K : Type) [Field K] [NumberField K] {η A : ℝ} (hη : 0 < η) (hA : 1 ≤ A) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 8) (B : ℝ), geoForm 3 F → ¬singularCodim F 1 → 6 ≤ effective F → 2 ≤ B →
      CardBound (abnormalInitialPoints F 6 B (A*B^(2/7:ℝ)) \ shortLinearComponentPoints F 4 B) (C*B^(6+η)) := by
  let θ := η/2
  have hθ : 0 < θ := half_pos hη
  obtain ⟨a,ha,zeros⟩ := normalCubic_codimTwoPointCount K 5
  obtain ⟨b,hb,number⟩ := abnormalRankSix_heightCount K hθ
  obtain ⟨c,hc,nonlinear⟩ := sectionOffLinearComponents_height_count K 4 θ hθ
    (cubicSection_componentEstimates hθ (four K 7 θ hθ))
  obtain ⟨g,hg,linear⟩ := remainingSectionLinearPoints K 8 4
  refine ⟨a+b*A^(7+θ)*(c+g),by positivity,?_⟩
  intro F B geo normal eff hB
  let G := geometric F
  have unit : 1 ≤ B := by linarith
  have pos := zero_lt_one.trans_le unit
  obtain ⟨s,hs,hcod⟩ := cubic_singularCodim_exists geo
  have nc : s ≠ 1 := fun eq ↦ normal (eq ▸ hcod)
  obtain ⟨v,dim,eq⟩ := hcod
  have sing : dimAtMost (singularCone G) 5 := Or.inr ⟨v,dim,by omega⟩
  have rank : 4 ≤ effective G := by rw [show effective G = effective F from effective_baseChange (E := Alg K) F]; omega
  let R := A*B^(2/7:ℝ)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow unit (by norm_num))
  let family := {U : Submodule K (Vec K 8) | finrank K U = 6 ∧ planeHeight U ≤ R ∧ ¬normalInitialSection F U 6 ∧
    ∃ z ∈ baseSpace U, eval z G ≠ 0}
  have bounded : CardBound family (b*R^(7+θ)) := (number F geo.1 geo.2.ne_zero sing R hR).subset
    fun _ h ↦ ⟨h.1,h.2.1,h.2.2.1⟩
  let parts (U : family) := atHeight {p ∈ hypersurface F | p.rep ∈ U.val ∧ p ∉ shortLinearComponentPoints F 4 B} B
  have each (U : family) : CardBound (parts U) ((c+g)*B^(4+θ)) := by
    let V := baseSpace U.val
    have rk : finrank (Alg K) V = 6 := (baseSpace_finrank U.val).trans U.property.1
    have proper := U.property.2.2.2
    have hi := nonlinear G V (geo.1.map _) rk proper B hB
    have lo := (linear G V (geo.1.map _) rk proper B unit).weaken
      (show g*B^4 ≤ g*B^(4+θ) by rw [← Real.rpow_ofNat B 4]; gcongr; linarith)
    rw [add_mul]
    apply (hi.union lo).subset
    rintro p ⟨⟨pF,inU,miss⟩,height⟩
    let x := extendVec (algebraMap K (Alg K)) p.rep
    have inV : x ∈ V := Submodule.subset_span ⟨_,inU,rfl⟩
    have onF : eval x G = 0 := (MvPolynomial.map_eval _ p.rep F).symm.trans
      ((congrArg (algebraMap K (Alg K)) (show eval p.rep F = 0 from pF)).trans (map_zero _))
    by_cases onW : ∃ W ∈ sectionLinearComponents G V 4, x ∈ W
    · obtain ⟨W,hW,member⟩ := onW
      refine Or.inr ⟨⟨W,hW,?_,member⟩,height⟩
      rcases geometricSpace_rationalPart (t := 4) W hW.1 with low | ⟨full,base⟩
      · exact Or.inl low
      · exact Or.inr (lt_of_not_ge fun cap ↦ miss ⟨rationalPart W,full,cap,base.symm ▸ hW.2.2,member⟩)
    · exact Or.inl ⟨⟨inV,onF,fun W h mem ↦ onW ⟨W,h,mem⟩⟩,height⟩
  have counted := cardBound_of_set_cover bounded (⋃ U, parts U) parts (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity) each
  have cost : b*R^(7+θ)*((c+g)*B^(4+θ)) ≤ b*A^(7+θ)*(c+g)*B^(6+η) := by
    rw [show R = _ from rfl,Real.mul_rpow (zero_le_one.trans hA) (Real.rpow_nonneg pos.le _),
      ← Real.rpow_mul pos.le]
    calc
      _ = (b*A^(7+θ)*(c+g))*B^((2/7)*(7+θ)+(4+θ)) := by
        rw [Real.rpow_add pos ((2/7)*(7+θ)) (4+θ)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by dsimp [θ]; linarith)) (by positivity)
  have zeroParts := (zeros G (geo.1.map _) geo.2 rank sing B unit).weaken
    (show a*B^(5+1:ℕ) ≤ a*B^(6+η) by rw [← Real.rpow_natCast]; gcongr; norm_num; exact hη.le)
  rw [add_mul]
  apply (zeroParts.union (counted.weaken cost)).subset
  rintro p ⟨⟨hp,U,rk,cap,inside,bad⟩,miss⟩
  by_cases proper : ∃ z ∈ baseSpace U, eval z G ≠ 0
  · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨U,rk,cap,bad,proper⟩,⟨hp.1,inside,miss⟩,hp.2⟩)
  · exact Or.inl ⟨⟨baseSpace U,⟨(baseSpace_finrank U).trans rk,by simpa using proper⟩,
      Submodule.subset_span ⟨_,inside,rfl⟩⟩,hp.2⟩

theorem abnormalRankSix_of_shortFourSpaces (four : Claim.cubicFourfolds)
    (K : Type) [Field K] [NumberField K] {η : ℝ} (hη : 0 < η)
    (short : ∃ C > (0:ℝ), ∀ (F : Poly K 8) (B : ℝ), geoForm 3 F → ¬singularCodim F 1 → 6 ≤ effective F → 2 ≤ B →
      CardBound (atHeight (shortLinearComponentPoints F 4 B) B) (C*B^(6+η))) : abnormalInitialEstimate K 7 2 6 η := by
  intro A hA
  obtain ⟨c,hc,other⟩ := abnormalRankSix_exceptShortFourSpaces four K hη hA
  obtain ⟨g,hg,spaces⟩ := short
  refine ⟨c+g,by positivity,?_⟩
  intro F B geo normal rank hB
  norm_num only [Nat.cast_ofNat,show (7:ℝ)-1=6 by norm_num,add_mul]
  apply ((other F B geo normal rank hB).union (spaces F B geo normal rank hB)).subset
  intro p hp
  by_cases on : p ∈ shortLinearComponentPoints F 4 B
  · exact Or.inr ⟨on,hp.1.2⟩
  · exact Or.inl ⟨hp,on⟩

end DimensionGrowth
