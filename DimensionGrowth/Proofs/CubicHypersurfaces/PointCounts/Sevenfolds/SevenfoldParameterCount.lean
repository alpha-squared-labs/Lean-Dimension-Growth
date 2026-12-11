/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldLinearComponents
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSmoothSpaceCount
import DimensionGrowth.Proofs.Algebra.Polynomials.DegreeOneSubspace

/-! Uniform arithmetic for the four-dimensional Plücker fibres in the sevenfold count with large Gauss image.
A top-dimensional degree-one component is the only case where the
fourfold estimates cannot be applied. Geometric components and heights
below two are included. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem fourfoldParameter_estimate_of_fixedDegrees (four : Claim.cubicFourfolds) (higher : FixedHigherDegreeHypersurfaceBounds)
    (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] (N δ : ℕ) (lo : 2 ≤ δ) {η : ℝ} (hη : 0 < η) :
    varietyEstimate K N δ (· = 4) η := by
  by_cases three : δ = 3
  · exact three ▸ four K N η hη
  obtain ⟨c,hc,count⟩ := projectiveBound_of_projection proj desc K N 4 δ lo η hη (by
    by_cases two : δ = 2
    · subst δ
      simpa only [Nat.cast_ofNat, show (6:ℝ)-2 = 4 by norm_num] using quad K 6 η hη
    exact higher K 4 δ (by decide) (by omega) η hη)
  exact ⟨c,hc,fun I _ prime degree eq ↦ eq ▸ count I prime (eq ▸ degree)⟩

theorem threeSpaceChart_count_of_fixedDegrees (four : Claim.cubicFourfolds) (higher : FixedHigherDegreeHypersurfaceBounds)
    (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] (b : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (e : ThreeSpacePivot) (S : Set (Vec (Alg K) 20)),
      complexity S b → dimAtMost S 4 → threeSpaceNoLinearFourfold e S → ∀ D ≥ (1:ℝ),
      CardBound {W : Vec K 20 | extendVec (algebraMap K (Alg K)) W ∈ S ∧
        planeHeight (LinearMap.range (chartSectionMap e W)) ≤ D} (C*D^(4+η)) := by
  classical
  obtain ⟨M,pieces⟩ := threeSpaceMinorCone_degreeCover b
  obtain ⟨c,hc,count⟩ := geometricComponents_height_count K 6560 M 4 (by decide) η hη
    (fun δ lo _ ↦ fourfoldParameter_estimate_of_fixedDegrees four higher desc proj quad K 6560 δ lo hη)
  let s := 4+η
  refine ⟨((M:ℝ)+1)*c*2^s,by positivity,?_⟩
  intro e S comp dim nonlinear D hD
  let k := Alg K
  let ι := algebraMap K k
  let Z := threeSpaceMinorCone e S
  obtain ⟨l,total,props,cover⟩ := pieces k e S comp dim
  have len : l.length ≤ M := by
    have h := (l.map (fun t ↦ t.2.2)).length_nsmul_le_sum 1 (by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
      exact (props t ht).2.2.1)
    exact (by simpa using h : l.length ≤ (l.map (fun t ↦ t.2.2)).sum).trans total
  let pts (i : Fin l.length) := atHeight (geometricIdealPoints K (l.get i).1) (2*D)
  have each (i : Fin l.length) : CardBound (pts i) (c*(2*D)^s) := by
    let t := l.get i
    have ht := l.get_mem i
    obtain ⟨le,prime,pos,degree,small,pivot⟩ := props _ ht
    have deg := (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _
      (List.mem_map_of_mem (f := fun t ↦ t.2.2) ht)).trans total
    apply count t.1 t.2.1 t.2.2 prime degree pos deg small _ (2*D) (by linarith)
    intro top
    by_contra! low
    have one : t.2.2 = 1 := by change 0 < t.2.2 at pos; omega
    obtain ⟨U,rank,locus⟩ := degreeOne_projective_subspace t.1 prime (one ▸ degree)
    apply nonlinear U (rank.trans (congrArg (·+1) top)) _ (locus ▸ zeroLocus_anti_mono le)
    by_contra! van
    apply pivot
    rw [← (vanishingIdeal_zeroLocus_eq_radical (K := k) t.1).trans prime.2.1.radical,locus]
    exact fun z hz ↦ (eval_X ..).trans (van z hz)
  let T := {W : Vec K 20 | extendVec ι W ∈ S ∧ planeHeight (LinearMap.range (chartSectionMap e W)) ≤ D}
  let P := threeSpaceMinorPoint (k := K) e
  have rational : CardBound (P '' T) ((Fintype.card (Fin l.length):ℝ)*(c*(2*D)^s)) := by
    apply cardBound_of_finite_cover _ pts _ each
    rintro _ ⟨W,hw,rfl⟩
    let z := threeSpaceMinorVector e (extendVec ι W)
    have member : z ∈ Z := ⟨_,hw.1,1,one_smul _ _⟩
    obtain ⟨t,ht,onT⟩ := (cover z (threeSpaceMinorVector_ne_zero e (extendVec ι W))).mp
      (fun g hg ↦ hg z member)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep K (threeSpaceMinorVector e W)
      (threeSpaceMinorVector_ne_zero e W)
    have lift : extendVec ι (P W).rep = ι (a:K) • z := by
      rw [show (P W).rep = (a:K) • threeSpaceMinorVector e W from rep.symm]
      rw [show z = _ from threeSpaceMinorVector_extend ι e W]
      exact funext fun j ↦ map_mul ι _ _
    refine ⟨i,?_,(threeSpaceMinorPoint_height K e W).trans_le (hw.2.trans (by linarith))⟩
    change extendVec ι (P W).rep ∈ zeroLocus k (l.get i).1
    exact lift ▸ homogeneous_zeroLocus_smul _ (props _ ht).2.1.1 onT _
  have inj := threeSpaceMinorPoint_injective (k := K) e
  refine ⟨(Set.finite_image_iff inj.injOn).mp rational.1,?_⟩
  change (T.ncard : ℝ) ≤ _
  rw [← Set.ncard_image_of_injective T inj]
  apply rational.2.trans
  rw [Fintype.card_fin,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ D)]
  have size : (l.length:ℝ) ≤ (M:ℝ)+1 := (Nat.cast_le.mpr len).trans (by linarith)
  dsimp only [s]
  calc
    _ ≤ ((M:ℝ)+1)*(c*(2^(4+η)*D^(4+η))) := by gcongr
    _ = _ := by ring

theorem threeSpaceChart_parameterCount (four : Claim.cubicFourfolds) (pub : Claim.publishedCounting)
    (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] (b : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (e : ThreeSpacePivot) (S : Set (Vec (Alg K) 20)),
      complexity S b → dimAtMost S 4 → threeSpaceNoLinearFourfold e S → ∀ D ≥ (1:ℝ),
      CardBound {W : Vec K 20 | extendVec (algebraMap K (Alg K)) W ∈ S ∧
        planeHeight (LinearMap.range (chartSectionMap e W)) ≤ D} (C*D^(4+η)) :=
  threeSpaceChart_count_of_fixedDegrees four (fixedHigherDegreeHypersurfaceBounds_of_published pub) desc proj quad K b hη

/-- A uniform geometric chart cover for all spaces of the selected family through
one rational point. The chart matrices are in the original coordinate order. -/
def sevenfoldPointCharts {K : Type} [Field K] (F : Poly K 9) (p : Point K 9) (S : Set (Submodule K (Vec K 9))) (b : ℕ) : Prop :=
  ∃ Z : ThreeSpacePivot → Set (Vec (Alg K) 20),
    (∀ e, complexity (Z e) b ∧ dimAtMost (Z e) 4 ∧
      ∀ v ∈ Z e, extendVec (algebraMap K (Alg K)) p.rep ∈ chartSection e v ∧
        ∀ y ∈ chartSection e v, eval y (geometric F) = 0) ∧
    ∀ W ∈ S, p.rep ∈ W → ∃ (e : ThreeSpacePivot) (v : Vec K 20),
      W = LinearMap.range (chartSectionMap e v) ∧ extendVec (algebraMap K (Alg K)) v ∈ Z e

theorem sevenfoldSmoothFibre_of_fixedDegrees (four : Claim.cubicFourfolds) (higher : FixedHigherDegreeHypersurfaceBounds)
    (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] (b : ℕ) :
    ∃ g > (0:ℝ), ∀ (F : Poly K 9) (S : Set (Submodule K (Vec K 9))) (R : ℝ), geoForm 3 F →
      (∀ p ∈ hypersurface F, p.rep ∉ singularCone F → sevenfoldPointCharts F p S b) →
      sevenfoldSmoothFibreBound F S R g := by
  classical
  obtain ⟨c,hc,count⟩ := threeSpaceChart_count_of_fixedDegrees four higher desc proj quad K b
    (show (0:ℝ) < 1/200 by norm_num)
  refine ⟨((Fintype.card ThreeSpacePivot:ℝ)+1)*c,by positivity,?_⟩
  intro F S R geo fibres p onF smooth D hD _
  obtain ⟨Z,geometry,cover⟩ := fibres p onF smooth
  let source (e : ThreeSpacePivot) := {v : Vec K 20 | extendVec (algebraMap K (Alg K)) v ∈ Z e ∧
    planeHeight (LinearMap.range (chartSectionMap e v)) ≤ D}
  let part (e : ThreeSpacePivot) := (fun v ↦ LinearMap.range (chartSectionMap e v)) '' source e
  have each (e : ThreeSpacePivot) : CardBound (part e) (c*D^(4+1/200:ℝ)) := by
    obtain ⟨cx,dim,incidence⟩ := geometry e
    let ι := algebraMap K (Alg K)
    have nz : extendVec ι p.rep ≠ 0 := fun eq ↦ p.rep_ne_zero
      (funext fun j ↦ ι.injective ((congrFun eq j).trans (map_zero ι).symm))
    have nonlinear := threeSpacePointFibre_noLinear e _ nz (geometric F) (geo.1.map _) geo.2 (Z e) incidence
    have bound := count e (Z e) cx dim nonlinear D hD
    exact ⟨bound.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le bound.1)).trans bound.2⟩
  apply (cardBound_of_finite_cover _ part ?_ each).weaken
  · have power : 0 ≤ D^(4+1/200:ℝ) := Real.rpow_nonneg (by linarith) _
    rw [← mul_assoc]
    gcongr
    linarith
  · rintro W ⟨member,through,small⟩
    obtain ⟨e,v,rfl,mem⟩ := cover W member through
    exact ⟨e,v,⟨mem,small⟩,rfl⟩

theorem sevenfoldSmoothFibreBound_of_charts (four : Claim.cubicFourfolds) (pub : Claim.publishedCounting)
    (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] (b : ℕ) :
    ∃ g > (0:ℝ), ∀ (F : Poly K 9) (S : Set (Submodule K (Vec K 9))) (R : ℝ), geoForm 3 F →
      (∀ p ∈ hypersurface F, p.rep ∉ singularCone F → sevenfoldPointCharts F p S b) →
      sevenfoldSmoothFibreBound F S R g :=
  sevenfoldSmoothFibre_of_fixedDegrees four (fixedHigherDegreeHypersurfaceBounds_of_published pub) desc proj quad K b

/-- Geometry still needed by the actual the sevenfold count with large Gauss image inference. The
same family covers the residual points and admits the pointwise chart cover; its complexity budget
is chosen before the cubic, the smooth point, and the height. -/
def sevenfoldResidualCharts (K : Type) [Field K] [NumberField K] (ε L : ℝ) : Prop :=
  ∃ (b : ℕ) (M A c : ℝ), 0 < M ∧ 1 ≤ A ∧ 0 < c ∧ ∀ (F : Poly K 9) (B : ℝ),
    geoForm 3 F → 2 ≤ B → ¬singularCodim F 1 → 8 ≤ effective F → shortFree F (M*B) →
    (6 ≤ affineDim (gaussCone (geometric F)) ∨ affineDim (singularCone (geometric F)) ≤ 4) →
    let R := A*B^(5/8:ℝ)
    ∃ S : Set (Submodule K (Vec K 9)), (∀ W ∈ S, finrank K W = 4 ∧ ∀ y ∈ W, eval y F = 0) ∧
      (∀ p ∈ hypersurface F, p.rep ∉ singularCone F → sevenfoldPointCharts F p S b) ∧
      CardBound {q ∈ sevenfoldSmoothResidual F B R L | ¬∃ W ∈ S, q.rep ∈ W ∧ planeHeight W ≤ R} (c*B^(7+ε))

theorem sevenfoldSpaceGeometry_of_fixedDegrees (four : Claim.cubicFourfolds) (higher : FixedHigherDegreeHypersurfaceBounds)
    (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] (ε L : ℝ) (charts : sevenfoldResidualCharts K ε L) :
    sevenfoldSpaceGeometry K ε L := by
  obtain ⟨b,M,A,c,hM,hA,hc,choose⟩ := charts
  obtain ⟨g,hg,estimate⟩ := sevenfoldSmoothFibre_of_fixedDegrees four higher desc proj quad K b
  refine ⟨M,A,g,c,hM,hA,hg,hc,?_⟩
  intro F B geo hB normal rank free scope
  obtain ⟨S,spaces,fibres,exceptions⟩ := choose F B geo hB normal rank free scope
  exact ⟨S,spaces,estimate F S _ geo fibres,exceptions⟩

theorem sevenfoldSpaceGeometry_of_charts (four : Claim.cubicFourfolds) (pub : Claim.publishedCounting)
    (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] (ε L : ℝ) (charts : sevenfoldResidualCharts K ε L) :
    sevenfoldSpaceGeometry K ε L :=
  sevenfoldSpaceGeometry_of_fixedDegrees four (fixedHigherDegreeHypersurfaceBounds_of_published pub) desc proj quad K ε L charts

end DimensionGrowth
