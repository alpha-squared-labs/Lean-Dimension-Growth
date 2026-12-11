/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldParentHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldInitialFlags
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalHyperplanePoints
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SectionSurfacePoints

/-! Original points on the abnormal five- and six-space parents.
After the large-Gauss cut, the two-row parent has only its nonlinear
contribution. For the three-row parent the remaining contribution retains
the marked point, a geometric four-space, and the original minimum frame. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def sevenfoldAbnormalParents {K : Type} [Field K] [NumberField K] (F : Poly K 9) (u : ℕ) (R : ℝ) :=
  {U : Submodule K (Vec K 9) | finrank K U = u+2 ∧ planeHeight U ≤ R ∧
    ¬normalInitialSection F U (u+2) ∧ ∃ z ∈ baseSpace U, eval z (geometric F) ≠ 0}

private theorem parentPointSum (K : Type) [Field K] [NumberField K] (r u : ℕ)
    (cap : r+1 ≤ 3) (dims : r+1+u = 7) {A η : ℝ} (hA : 1 ≤ A) (hη : 0 < η)
    (part : Poly K 9 → Submodule K (Vec K 9) → ℝ → Set (Point K 9))
    (perParent : ∃ c > (0:ℝ), ∀ F : Poly K 9, F.IsHomogeneous 3 → ∀ U : Submodule K (Vec K 9),
      finrank K U = u+2 → (∃ z ∈ baseSpace U, eval z (geometric F) ≠ 0) → ∀ B ≥ (2:ℝ),
      CardBound (part F U B) (c*B^((u:ℝ)+η/2))) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F → dimAtMost (singularCone (geometric F)) 6 → 2 ≤ B →
      CardBound {p | ∃ U ∈ sevenfoldAbnormalParents F u (A*B^(((r+1:ℕ):ℝ)/8)), p ∈ part F U B} (C*B^(7+η)) := by
  let θ := η/2
  have positive : 0 < θ := half_pos hη
  obtain ⟨a,ha,parents⟩ := sevenfold_abnormalParentHeight K r (u+2) cap (by omega) positive
  obtain ⟨c,hc,points⟩ := perParent
  refine ⟨a*A^(8+θ)*c,by positivity,?_⟩
  intro F B geo sing hB
  let q := ((r+1:ℕ):ℝ)/8
  let R := A*B^q
  have unit : 1 ≤ B := by linarith
  have pos := zero_lt_one.trans_le unit
  have nn : 0 ≤ q := by dsimp [q]; positivity
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow unit nn)
  let family := sevenfoldAbnormalParents F u R
  have bounded : CardBound family (a*R^(8+θ)) := (parents F geo.1 geo.2.ne_zero sing R hR).subset
    fun _ h ↦ ⟨h.1,h.2.1,h.2.2.1⟩
  let parts (U : family) := part F U.val B
  have count := cardBound_of_set_cover bounded {p | ∃ U ∈ family, p ∈ part F U B} parts
    (by rintro p ⟨U,hU,member⟩; exact ⟨⟨U,hU⟩,member⟩)
    (by positivity : 0 ≤ c*B^((u:ℝ)+θ)) (fun U ↦ points F geo.1 U.val U.property.1 U.property.2.2.2 B hB)
  apply count.weaken
  have total : ((r+1:ℕ):ℝ) + (u:ℝ) = 7 := by exact_mod_cast dims
  have small : q ≤ 1 := (div_le_one (by norm_num : (0:ℝ) < 8)).mpr
    (by exact_mod_cast (show r+1 ≤ 8 by omega))
  have extra : q*θ ≤ θ := (mul_le_mul_of_nonneg_right small positive.le).trans_eq (one_mul _)
  rw [show R = _ from rfl,Real.mul_rpow (zero_le_one.trans hA) (Real.rpow_nonneg pos.le _),← Real.rpow_mul pos.le]
  calc
    _ = (a*A^(8+θ)*c)*B^(q*(8+θ)+((u:ℝ)+θ)) := by rw [Real.rpow_add pos (q*(8+θ)) ((u:ℝ)+θ)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by
      have hq : q*8 = ((r+1:ℕ):ℝ) := by dsimp [q]; ring
      rw [mul_add,hq]; dsimp only [θ] at *; linarith)) (by positivity)

def sevenfoldNonlinearParentPoints {K : Type} [Field K] [NumberField K] (F : Poly K 9)
    (u : ℕ) (B R : ℝ) : Set (Point K 9) :=
  {p | ∃ U ∈ sevenfoldAbnormalParents F u R, p ∈ atHeight (sectionOffLinearComponents K (geometric F) (baseSpace U) u) B}

theorem sevenfold_nonlinearParentCount (K : Type) [Field K] [NumberField K] (r u : ℕ)
    (cap : r+1 ≤ 3) (dims : r+1+u = 7) {A η : ℝ} (hA : 1 ≤ A) (hη : 0 < η)
    (cubic : ∀ θ > (0:ℝ), varietyEstimate K 8 3 (· = u) θ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F → dimAtMost (singularCone (geometric F)) 6 → 2 ≤ B →
      CardBound (sevenfoldNonlinearParentPoints F u B (A*B^(((r+1:ℕ):ℝ)/8))) (C*B^(7+η)) := by
  apply parentPointSum K r u cap dims hA hη (fun F U B ↦
    atHeight (sectionOffLinearComponents K (geometric F) (baseSpace U) u) B)
  have pos := half_pos hη
  obtain ⟨c,hc,points⟩ := sectionOffLinearComponents_height_count K u (η/2) pos
    (cubicSection_componentEstimates pos (cubic _ pos))
  exact ⟨c,hc,fun F hom U rk ↦ points _ _ (hom.map _) ((baseSpace_finrank U).trans rk)⟩

/-- Each non-descended four-space has rational rank at most four. The
same per-parent count covers descended components of Plücker height above B. -/
def sevenfoldRemainingLinearPoints {K : Type} [Field K] [NumberField K] (F : Poly K 9)
    (U : Submodule K (Vec K 9)) (B : ℝ) : Set (Point K 9) :=
  atHeight {p | ∃ W ∈ sectionLinearComponents (geometric F) (baseSpace U) 4,
    (finrank K (rationalPart W) ≤ 4 ∨ B < planeHeight (rationalPart W)) ∧
      extendVec (algebraMap K (Alg K)) p.rep ∈ W} B

theorem sevenfold_remainingLinearParentCount (K : Type) [Field K] [NumberField K] {A η : ℝ}
    (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F → dimAtMost (singularCone (geometric F)) 6 → 2 ≤ B →
      CardBound {p | ∃ U ∈ sevenfoldAbnormalParents F 4 (A*B^(3/8:ℝ)),
        p ∈ sevenfoldRemainingLinearPoints F U B} (C*B^(7+η)) := by
  apply parentPointSum K 2 4 (by decide) rfl hA hη sevenfoldRemainingLinearPoints
  obtain ⟨c,hc,points⟩ := remainingSectionLinearPoints K 9 4
  refine ⟨c,zero_lt_one.trans_le hc,?_⟩
  intro F hom U rk proper B hB
  have unit : 1 ≤ B := by linarith
  apply (points _ _ (hom.map _) ((baseSpace_finrank U).trans rk) proper B unit).weaken
  rw [← Real.rpow_ofNat B 4]
  apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit ?_) (zero_le_one.trans hc)
  push_cast; linarith

/-- The marked point belongs to a K-rational four-space of height at most B
in the actual three-row parent of an eight-row minimum frame. -/
def sevenfoldMarkedFourParentPoints {K : Type} [Field K] [NumberField K] (F : Poly K 9) (B : ℝ) :
    Set (Point K 9) :=
  {p ∈ atHeight (hypersurface F) B | ∃ z : Fin 8 → Vec K 9, LinearIndependent K z ∧
    Submodule.span K (Set.range z) = coordinateAnnihilator (K ∙ p.rep) ∧
    (∀ i, z i ∈ integralBox K 9 (pointNormalWidth p i)) ∧
    let U := baseSpace (coordinateAnnihilator (normalPrefix z 3))
    (∃ y ∈ U, eval y (geometric F) ≠ 0) ∧ ∃ W : Submodule K (Vec K 9),
      baseSpace W ∈ sectionLinearComponents (geometric F) U 4 ∧ planeHeight W ≤ B ∧ p.rep ∈ W}

def sevenfoldMarkedFourEstimate (K : Type) [Field K] [NumberField K] (ε : ℝ) : Prop :=
  ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F → 2 ≤ B →
    ¬singularCodim F 1 → 8 ≤ effective F → shortFree F (M*B) → 6 ≤ affineDim (gaussCone (geometric F)) →
    CardBound (sevenfoldMarkedFourParentPoints F B) (c*B^(7+ε))

theorem sevenfold_abnormalMinimum_of_fourParents (lattice : Claim.latticeMinima)
    (four : Claim.cubicFourfolds) (five : Claim.cubicFivefolds)
    (K : Type) [Field K] [NumberField K] {ε : ℝ} (hε : 0 < ε) (linear : sevenfoldMarkedFourEstimate K ε) :
    sevenfoldAbnormalMinimumEstimate K ε := by
  obtain ⟨c₃,hc₃,cap₃⟩ := minimumPrefix_height lattice K 8 3 (by decide) (by decide)
  obtain ⟨c₂,hc₂,cap₂⟩ := minimumPrefix_height lattice K 8 2 (by decide) (by decide)
  obtain ⟨a,ha,three⟩ := sevenfold_nonlinearParentCount K 2 4 (by decide) rfl hc₃ hε (four K 8)
  obtain ⟨b,hb,two⟩ := sevenfold_nonlinearParentCount K 1 5 (by decide) rfl hc₂ hε (five K 8)
  obtain ⟨d,hd,other⟩ := sevenfold_remainingLinearParentCount K hc₃ hε
  obtain ⟨_,c,hc,gaussCut⟩ := sevenfoldGaussOpen_height K
  obtain ⟨_,_,frame⟩ := pointAnnihilator_orderedFrame lattice K 8
  obtain ⟨M,g,hM,hg,marked⟩ := linear
  refine ⟨M,a+b+c+(d+g),hM,by positivity,?_⟩
  intro F B geo hB normal rank free large
  have unit : 1 ≤ B := by linarith
  obtain ⟨e,pos,v,dim,eq⟩ := cubic_singularCodim_exists geo
  have ne : e ≠ 1 := fun h ↦ normal (h ▸ (show singularCodim F e from ⟨v,dim,eq⟩))
  have sing : dimAtMost (singularCone (geometric F)) 6 := Or.inr ⟨_,dim,by omega⟩
  obtain ⟨O,_,avoid,cut⟩ := gaussCut F geo large
  have outside := (cut B unit).weaken (show c*B^7 ≤ c*B^(7+ε) by
    rw [← Real.rpow_ofNat B 7]; gcongr; linarith)
  simp only [add_mul]
  apply ((((three F B geo sing hB).union (two F B geo sing hB)).union outside).union
    ((other F B geo sing hB).union (marked F B geo hB normal rank free large))).subset
  rintro p ⟨hp,miss⟩
  let x := extendVec (algebraMap K (Alg K)) p.rep
  by_cases inO : x ∈ O
  case neg => exact Or.inl (Or.inr ⟨hp,inO⟩)
  obtain ⟨z,ind,sp,_,widths,_⟩ := frame p
  let U (i : ℕ) := coordinateAnnihilator (normalPrefix z i)
  have box (i) := (widths i).2
  have ranks (i) (hi : i ≤ 8) : finrank K (U i) = 9-i := by
    have s := coordinateAnnihilator_rank (normalPrefix z i)
    rw [normalPrefix_rank z ind hi] at s
    change i + finrank K (U i) = 9 at s
    omega
  have through (i) (hi : i ≤ 8) : x ∈ baseSpace (U i) := by
    apply Submodule.subset_span
    refine ⟨p.rep,(mem_coordinateAnnihilator _ _).mpr (fun v hv ↦ (dotProduct_comm ..).trans ?_),rfl⟩
    apply (mem_coordinateAnnihilator _ _).mp _ _ (Submodule.mem_span_singleton_self _)
    exact ((normalPrefix_mono z hi).trans_eq ((normalPrefix_full z).trans sp)) hv
  have onF : eval x (geometric F) = 0 := (MvPolynomial.map_eval _ p.rep F).symm.trans
    ((congrArg (algebraMap K (Alg K)) (show eval p.rep F = 0 from hp.1)).trans (map_zero _))
  have proper (i) (hi : i ≤ 3) : ∃ y ∈ baseSpace (U i), eval y (geometric F) ≠ 0 := by
    by_contra! all
    exact avoid _ (by rw [baseSpace_finrank,ranks i (by omega)]; omega) all x inO (through i (by omega))
  by_cases good : normalInitialSection F (U 3) 6
  · have bad := fun second ↦ miss ⟨z,ind,sp,box,good,second⟩
    refine Or.inl (Or.inl (Or.inr ⟨U 2,⟨ranks 2 (by decide),cap₂ p z ind box B unit hp.2,bad,proper 2 (by decide)⟩,
      ⟨through 2 (by decide),onF,?_⟩,hp.2⟩))
    intro W hW member
    exact avoid W hW.1.ge hW.2.2 x inO member
  · by_cases fourSpace : ∃ W ∈ sectionLinearComponents (geometric F) (baseSpace (U 3)) 4, x ∈ W
    · obtain ⟨W,hW,member⟩ := fourSpace
      have parent : U 3 ∈ sevenfoldAbnormalParents F 4 (c₃*B^(3/8:ℝ)) :=
        ⟨ranks 3 (by decide),cap₃ p z ind box B unit hp.2,good,proper 3 le_rfl⟩
      rcases geometricSpace_rationalPart W hW.1 with low | ⟨_,desc⟩
      · exact Or.inr (Or.inl ⟨U 3,parent,⟨W,hW,Or.inl low,member⟩,hp.2⟩)
      · by_cases short : planeHeight (rationalPart W) ≤ B
        · exact Or.inr (Or.inr ⟨hp,z,ind,sp,box,proper 3 le_rfl,rationalPart W,desc.symm ▸ hW,short,member⟩)
        · exact Or.inr (Or.inl ⟨U 3,parent,⟨W,hW,Or.inr (lt_of_not_ge short),member⟩,hp.2⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨U 3,⟨ranks 3 (by decide),cap₃ p z ind box B unit hp.2,good,proper 3 le_rfl⟩,
        ⟨through 3 (by decide),onF,fun W hw hx ↦ fourSpace ⟨W,hw,hx⟩⟩,hp.2⟩))

end DimensionGrowth
