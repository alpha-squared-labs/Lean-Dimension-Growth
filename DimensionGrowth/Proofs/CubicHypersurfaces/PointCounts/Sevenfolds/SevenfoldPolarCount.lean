/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedHigherDegreeHypersurfaceBounds
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMaximalSpaces
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.Quadrics
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SectionSurfacePoints
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.NormalSectionSingularPoints
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! The singular-witness count in the sevenfold count with large Gauss image. A linear component
of a proper polar cut is a six-space on the original cubic. Count their union once before summing
the nonlinear parts of the polars over the original field. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def onCubicSixSpace {K : Type} [Field K] (F : Poly K 9) (q : Point K 9) : Prop :=
  ∃ W ∈ cubicCodimTwoSpaces (d := 6) (geometric F),
    extendVec (algebraMap K (Alg K)) q.rep ∈ W

def shortSingularPolar {K : Type} [Field K] [NumberField K]
    (F : Poly K 9) (q : Point K 9) (T : ℝ) : Prop :=
  ∃ p : Point K 9, p.rep ∈ singularCone F ∧ p.mulHeight ≤ T ∧
    polar F p.rep ≠ 0 ∧ eval q.rep (polar F p.rep) = 0

private theorem sixfold_componentEstimates_of_fixedDegrees (six : Claim.cubicSixfolds) (higher : FixedHigherDegreeHypersurfaceBounds)
    (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] {η : ℝ} (hη : 0 < η) (δ : ℕ) (lo : 2 ≤ δ) :
    varietyEstimate K 8 δ (· = 6) η := by
  by_cases three : δ = 3
  · exact three ▸ six K 8 η hη
  obtain ⟨c,hc,count⟩ := projectiveBound_of_projection proj desc K 8 6 δ lo η hη (by
    by_cases two : δ = 2
    · subst δ
      simpa only [Nat.cast_ofNat,show (8:ℝ)-2 = 6 by norm_num] using quad K 8 η hη
    exact higher K 6 δ (by decide) (by omega) η hη)
  exact ⟨c,hc,fun I _ prime degree eq ↦ eq ▸ count I prime (eq ▸ degree)⟩

private theorem geometric_eval_zero {K : Type} [Field K] {n : ℕ} (x : Vec K n)
    (F : Poly K n) (van : eval x F = 0) :
    eval (extendVec (algebraMap K (Alg K)) x) (geometric F) = 0 :=
  (MvPolynomial.map_eval _ x F).symm.trans (van ▸ map_zero _)

/-- A nonzero quadric cuts at most six geometric components out of the cubic.
Off the ambient six-spaces their rational points satisfy dimension growth,
with one constant for all equations of both degrees. -/
theorem sevenfoldQuadricCut_of_fixedDegrees (six : Claim.cubicSixfolds) (higher : FixedHigherDegreeHypersurfaceBounds)
    (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection) (quadric : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] {η : ℝ} (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F Q : Poly K 9), geoForm 3 F → Q.IsHomogeneous 2 → Q ≠ 0 →
      ∀ B ≥ (2:ℝ), CardBound {q ∈ atHeight (hypersurface F) B |
        eval q.rep Q = 0 ∧ ¬onCubicSixSpace F q} (C*B^(6+η)) := by
  classical
  obtain ⟨c,hc,count⟩ := geometricComponents_height_count K 8 6 6 (by decide) η hη
    (fun δ lo _ ↦ sixfold_componentEstimates_of_fixedDegrees six higher desc proj quadric K hη δ lo)
  refine ⟨6*c,by positivity,?_⟩
  intro F Q geo quad nz B hB
  let k := Alg K
  let I := Ideal.span {geometric F}
  have hom : (geometric F).IsHomogeneous 3 := geo.1.map _
  have hQ : (geometric Q).IsHomogeneous 2 := quad.map _
  have proper : geometric Q ∉ I := by
    intro mem
    have nonzero : geometric Q ≠ 0 := (map_ne_zero_iff _
      (MvPolynomial.map_injective _ (algebraMap K k).injective)).mpr nz
    have deg := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp mem) nonzero
    rw [hom.totalDegree geo.2.ne_zero,hQ.totalDegree nonzero] at deg
    omega
  obtain ⟨l,total,props,cover⟩ := properSection_components (d := 7) I
    (projectiveIdeal_of_irreducibleForm hom geo.2 (by decide))
    (hypersurface_dimDegree hom geo.2.ne_zero (by decide)) hQ proper (by decide)
  have budget : (l.map (fun t ↦ t.2.2)).sum ≤ 6 := total
  have len : l.length ≤ 6 := by
    have h := (l.map (fun t ↦ t.2.2)).length_nsmul_le_sum 1 (by
      intro a ha; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
      exact (props t ht).2.2.2.1)
    exact (by simpa using h : l.length ≤ (l.map (fun t ↦ t.2.2)).sum).trans budget
  let T := {i : Fin l.length // 2 ≤ (l.get i).2.2}
  let pts (i : T) := atHeight (geometricIdealPoints K (l.get i.val).1) B
  have each (i : T) : CardBound (pts i) (c*B^(6+η)) := by
    have mem := l.get_mem i.val
    obtain ⟨_,prime,dim,pos,degree⟩ := props _ mem
    have small := (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _
      (List.mem_map_of_mem (f := fun t ↦ t.2.2) mem)).trans budget
    exact count _ _ _ prime degree pos small (by omega) (fun _ ↦ i.property) B hB
  refine (cardBound_of_finite_cover _ pts ?_ each).weaken ?_
  · rintro q ⟨⟨onF,height⟩,onQ,out⟩
    let x := extendVec (algebraMap K k) q.rep
    have nx : x ≠ 0 := fun eq ↦ q.rep_ne_zero
      (funext fun i ↦ (algebraMap K k).injective ((congrFun eq i).trans (map_zero _).symm))
    have inI : x ∈ zeroLocus k I := by
      rw [show I = Ideal.span {geometric F} from rfl,zeroLocus_span]
      simpa only [Set.mem_ofPred_eq,Set.forall_mem_singleton,MvPolynomial.aeval_eq_eval] using
        geometric_eval_zero q.rep F onF
    obtain ⟨t,ht,onT⟩ := (cover x nx).mp ((mem_zeroLocus_principalSection I _ x).mpr
      ⟨inI,geometric_eval_zero q.rep Q onQ⟩)
    obtain ⟨minimal,prime,dim,pos,degree⟩ := props t ht
    have nonlinear : 2 ≤ t.2.2 := by
      by_contra! small
      have one : t.2.2 = 1 := by omega
      obtain ⟨W,rk,locus⟩ := degreeOne_projective_subspace t.1 prime (one ▸ degree)
      apply out
      refine ⟨W,⟨rk.trans dim,?_⟩,locus.le onT⟩
      intro y hy
      have inCut := zeroLocus_anti_mono (K := k) minimal.le (locus.ge hy)
      exact inCut _ (show geometric F ∈ I ⊔ Ideal.span {geometric Q} from
        (le_sup_left : I ≤ _) (Ideal.mem_span_singleton_self _))
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨⟨i,nonlinear⟩,onT,height⟩
  · have num : Fintype.card T ≤ 6 := (Fintype.card_subtype_le _).trans (by simpa using len)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast num) (by positivity)

theorem sevenfoldQuadricCut_offSixSpaces (six : Claim.cubicSixfolds) (pub : Claim.publishedCounting)
    (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection) (quadric : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] {η : ℝ} (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F Q : Poly K 9), geoForm 3 F → Q.IsHomogeneous 2 → Q ≠ 0 →
      ∀ B ≥ (2:ℝ), CardBound {q ∈ atHeight (hypersurface F) B |
        eval q.rep Q = 0 ∧ ¬onCubicSixSpace F q} (C*B^(6+η)) :=
  sevenfoldQuadricCut_of_fixedDegrees six (fixedHigherDegreeHypersurfaceBounds_of_published pub) desc proj quadric K hη

/-- The singular projective witnesses of height at most T are counted in
their original coordinates. Normality in codimension one gives affine
dimension at most six for the singular cone. -/
theorem sevenfoldSingularWitness_count (boxes : Claim.boxesAndGrid) (K : Type) [Field K] [NumberField K] :
    ∃ C > (0:ℝ), ∀ (F : Poly K 9), F.IsHomogeneous 3 →
      dimAtMost (singularCone (geometric F)) 6 → ∀ T ≥ (1:ℝ),
      CardBound (atHeight {p : Point K 9 | p.rep ∈ singularCone F} T) (C*T^6) := by
  obtain ⟨c,hc,count⟩ := constructibleCone_heightCount_of_grid K 9 (9+max (9+1) 3+1) 6 (by
    obtain ⟨c,h⟩ := boxes.2 (9+max (9+1) 3+1) 9
    exact ⟨c,fun Z G ↦ h (Alg K) Z G 6⟩)
  refine ⟨c,hc,?_⟩
  intro F hom dim T hT
  let G := geometric F
  have hg : G.IsHomogeneous 3 := hom.map _
  have complex : complexity (singularCone G) (9+max (9+1) 3+1) :=
    singularChart_carrier G ▸ Chart.complexity_carrier (singularChart_bounded_general hg.totalDegree_le)
  have cone (x) (hx : x ∈ singularCone G) (a : Alg K) : a • x ∈ singularCone G := by
    refine ⟨by rw [hg.eval_smul,hx.1,mul_zero],fun i ↦ ?_⟩
    rw [(show (pderiv i G).IsHomogeneous 2 from hg.pderiv).eval_smul,hx.2 i,mul_zero]
  apply (count _ complex dim cone T hT).subset
  rintro p ⟨h,height⟩
  refine ⟨⟨geometric_eval_zero p.rep F h.1,fun i ↦ ?_⟩,height⟩
  change eval (extendVec (algebraMap K (Alg K)) p.rep) (pderiv i (map (algebraMap K (Alg K)) F)) = 0
  rw [pderiv_map]
  exact geometric_eval_zero p.rep _ (h.2 i)

/-- At the three-space cutoff, all geometric six-spaces and all nonvertex
singular witness polars together contribute O(B^7). The witness height
multiplier is fixed before the cubic and the point-height cutoff. -/
theorem sevenfoldSingularPolars_of_fixedDegrees (six : Claim.cubicSixfolds) (higher : FixedHigherDegreeHypersurfaceBounds)
    (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection) (quad : Claim.quadrics) (boxes : Claim.boxesAndGrid)
    (K : Type) [Field K] [NumberField K] {L : ℝ} (hL : 1 ≤ L) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F → ¬singularCodim F 1 →
      8 ≤ effective F → 2 ≤ B → CardBound {q ∈ atHeight (hypersurface F) B |
        onCubicSixSpace F q ∨ shortSingularPolar F q (L*B^(5/32:ℝ))} (C*B^7) := by
  obtain ⟨a,ha,planes⟩ := normalCubic_codimTwoPointCount K 6
  obtain ⟨b,hb,witnesses⟩ := sevenfoldSingularWitness_count boxes K
  obtain ⟨c,hc,cut⟩ := sevenfoldQuadricCut_of_fixedDegrees six higher desc proj quad K (η := 1/16) (by norm_num)
  refine ⟨a+b*L^6*c,by positivity,?_⟩
  intro F B geo normal rank hB
  have unit : 1 ≤ B := by linarith
  have pos := zero_lt_one.trans_le unit
  obtain ⟨s,hs,sc⟩ := cubic_singularCodim_exists geo
  have ne : s ≠ 1 := fun eq ↦ normal (eq ▸ sc)
  obtain ⟨e,de,rel⟩ := sc
  have dim : dimAtMost (singularCone (geometric F)) 6 := Or.inr ⟨e,de,by omega⟩
  have eff : 4 ≤ effective (geometric F) := by rw [geometric,effective_baseChange]; omega
  let T := L*B^(5/32:ℝ)
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le hL (Real.one_le_rpow unit (by norm_num))
  let I := atHeight {p : Point K 9 | p.rep ∈ singularCone F ∧ polar F p.rep ≠ 0} T
  have number : CardBound I (b*T^6) := (witnesses F geo.1 dim T hT).subset (fun _ h ↦ ⟨h.1.1,h.2⟩)
  let part (p : I) := {q ∈ atHeight (hypersurface F) B | eval q.rep (polar F p.val.rep) = 0 ∧ ¬onCubicSixSpace F q}
  have each (p : I) : CardBound (part p) (c*B^(6+1/16:ℝ)) :=
    cut F _ geo (cubicPolar_homogeneous geo.1 _) p.property.1.2 B hB
  have allParts := cardBound_of_set_cover number (⋃ p, part p) part (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity) each
  have powers : (B^(5/32:ℝ))^6 * B^(6+1/16:ℝ) = B^7 := by
    rw [← Real.rpow_mul_natCast pos.le,← Real.rpow_add pos]
    norm_num
  have cost : b*T^6*(c*B^(6+1/16:ℝ)) = b*L^6*c*B^7 := calc
    _ = b*L^6*c*((B^(5/32:ℝ))^6 * B^(6+1/16:ℝ)) := by dsimp only [T]; rw [mul_pow]; ring
    _ = _ := by rw [powers]
  have linear := planes (geometric F) (geo.1.map _) geo.2 eff dim B unit
  rw [add_mul]
  apply (linear.union (allParts.weaken cost.le)).subset
  rintro q ⟨hq,hit⟩
  by_cases on : onCubicSixSpace F q
  · exact Or.inl ⟨on,hq.2⟩
  obtain ⟨p,sp,ht,np,van⟩ := hit.resolve_left on
  exact Or.inr (Set.mem_iUnion.mpr ⟨⟨p,⟨sp,np⟩,ht⟩,hq,van,on⟩)

theorem sevenfoldSingularPolars_at_cutoff (six : Claim.cubicSixfolds) (pub : Claim.publishedCounting)
    (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection) (quad : Claim.quadrics) (boxes : Claim.boxesAndGrid)
    (K : Type) [Field K] [NumberField K] {L : ℝ} (hL : 1 ≤ L) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F → ¬singularCodim F 1 →
      8 ≤ effective F → 2 ≤ B → CardBound {q ∈ atHeight (hypersurface F) B |
        onCubicSixSpace F q ∨ shortSingularPolar F q (L*B^(5/32:ℝ))} (C*B^7) :=
  sevenfoldSingularPolars_of_fixedDegrees six (fixedHigherDegreeHypersurfaceBounds_of_published pub) desc proj quad boxes K hL

end DimensionGrowth
