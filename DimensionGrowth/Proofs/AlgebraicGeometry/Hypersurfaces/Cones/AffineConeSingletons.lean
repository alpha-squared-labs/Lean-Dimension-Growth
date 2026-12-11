/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularLineCubicCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularConeGenerators
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeSpan
public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.WeightedAffineCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Algebra.MvPolynomial.Funext

/-! The remaining arithmetic implication in the ruled affine cubic estimate. The integral
polynomial used in the small-weight estimate is reconstructed on the
original box. The constants and the exponent controlling its coefficients
are chosen before the cubic, its vertex, and the box. -/

@[expose] public noncomputable section
open Module MvPolynomial NumberField
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K]

def coneDirectionSpan (f : Poly K 3) (v : Vec K 3) (B : ℝ) : Submodule K (Vec K 3) :=
  Submodule.span K ((fun x ↦ x-v) '' zeroBox f B)

def coneSingletonPoints (f : Poly K 3) (v : Vec K 3) (B : ℝ) : Set (Vec K 3) :=
  {x ∈ zeroBox f B | x ≠ v ∧ ∀ y ∈ integralBox K 3 B, y-v ∈ K ∙ (x-v) → y = x}

/-- The singleton-generator count for a ruled affine cubic. The integral equation
has polynomial coefficient size, its weighted height is below B, the
vertex is high, and the represented directions span the entire space. -/
def smallWeightSingletonEstimate (K : Type) [Field K] [NumberField K] (A ε : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ (g : Poly (𝓞 K) 3) (v : Vec K 3) (B : ℝ),
    let f := MvPolynomial.map (algebraMap (𝓞 K) K) g
    2 ≤ B → g.totalDegree = 3 → smoothTop f → largeCoefficients f (B^A) →
    (∀ x, eval x f = eval (x-v) (homogeneousComponent 3 f)) →
    weightedCoefficientHeight g B < B → B^(1/2:ℝ) < Height.mulHeight (Fin.snoc v 1) →
    coneDirectionSpan f v B = ⊤ → CardBound (coneSingletonPoints f v B) (C*B^(1+ε))

omit [NumberField K] in
theorem cubicAffine_geometric {f : Poly K 3} (deg : f.totalDegree = 3)
    (top : geoForm 3 (homogeneousComponent 3 f)) : Irreducible (geometric f) := by
  let ι := algebraMap K (Alg K)
  let p := geometric f
  have pd : p.totalDegree = 3 := by
    change (MvPolynomial.map ι f).totalDegree = 3
    simpa only [totalDegree,support_map_of_injective f ι.injective] using deg
  have eq : firstChart 1 (homogenized p 3) = p :=
    MvPolynomial.funext fun x ↦ (firstChart_eval ..).trans (homogenized_atOne p pd.le x)
  have b := homogenized_cubicBoundary p
  rw [show p = MvPolynomial.map ι f from rfl,← boundary_map_homogeneousComponent] at b
  have irr := cubic_irreducible_of_linearSection (cubicInfinity (Alg K)) (homogenized_homogeneous p 3) (b ▸ top.2)
  have h := firstChart_irreducible (homogenized_homogeneous p 3) irr (by decide) ((congrArg totalDegree eq).trans pd)
  rwa [eq] at h

/-- Either a proper second equation already bounds the original points
by O_K(B), or a scalar multiple has an integral model of size B^A. -/
theorem affineTernaryCubic_boxModel (K : Type) [Field K] [NumberField K] :
    ∃ (A C : ℝ), 1 ≤ A ∧ 0 < C ∧ ∀ (f : Poly K 3) (B : ℝ), 2 ≤ B →
      f.totalDegree = 3 → geoForm 3 (homogeneousComponent 3 f) →
      CardBound (zeroBox f B) (C*B) ∨ ∃ (s : K) (g : Poly (𝓞 K) 3), s ≠ 0 ∧
        MvPolynomial.map (algebraMap (𝓞 K) K) g = s • f ∧ largeCoefficients (s • f) (B^A) := by
  classical
  let E := (Finsupp.finite_of_degree_le (σ := Fin 3) 3).toFinset
  obtain ⟨M,rec⟩ := polynomialCoefficient_reconstruction K 3 3 E.card (by decide)
  obtain ⟨A,hA,power⟩ := constant_times_power_bound M (3*E.card:ℕ)
  refine ⟨A,max 1 M,hA,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro f B hB deg top
  have scl : f.support ⊆ E := fun e he ↦ (Finsupp.finite_of_degree_le (σ := Fin 3) 3).mem_toFinset.mpr
    ((le_totalDegree he).trans_eq deg)
  rcases rec B (by linarith) f (cubicAffine_geometric deg top) deg.le
    ((Nat.sub_le ..).trans (Finset.card_le_card scl)) with small | ⟨s,ns,coeff⟩
  · left
    have est : CardBound (zeroBox f B) (M*B) := by norm_num at small; exact small
    exact est.weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith))
  right
  obtain ⟨g,hg⟩ : s • f ∈ Set.range (MvPolynomial.map (algebraMap (𝓞 K) K)) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨e,he,rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_,(coeff e he).1⟩,rfl⟩
  exact ⟨s,g,ns,hg,fun e he ↦ ⟨(coeff e he).1,fun v ↦ ((coeff e he).2 v).trans
    (by simpa only [Real.rpow_natCast] using power B hB)⟩⟩

private theorem translatedCone_cover {f : Poly K 3} {v : Vec K 3} (B : ℝ)
    (translated : ∀ x, eval x f = eval (x-v) (homogeneousComponent 3 f)) :
    zeroBox f B ⊆ ({v} ∪ {x ∈ integralBox K 3 B | ∃ p ∈ hypersurface (homogeneousComponent 3 f),
      x ∈ translateSet (K ∙ p.rep) v ∧ ∃ y ∈ translateSet (K ∙ p.rep) v ∩ integralBox K 3 B, x ≠ y}) ∪
      coneSingletonPoints f v B := by
  intro x hx
  by_cases atVertex : x = v
  · exact Or.inl (Or.inl atVertex)
  by_cases unique : ∀ y ∈ integralBox K 3 B, y-v ∈ K ∙ (x-v) → y = x
  · exact Or.inr ⟨hx,atVertex,unique⟩
  push Not at unique
  obtain ⟨y,hy,hyLine,ne⟩ := unique
  let d := x-v
  have nz : d ≠ 0 := sub_ne_zero.mpr atVertex
  let p := Projectivization.mk K d nz
  obtain ⟨s,rep⟩ := Projectivization.exists_smul_eq_mk_rep K d nz
  change (s:K) • d = p.rep at rep
  have span : K ∙ p.rep = K ∙ d := by rw [← rep,Submodule.span_singleton_smul_eq s.isUnit]
  refine Or.inl (Or.inr ⟨hx.1,p,?_,?_,y,⟨?_,hy⟩,ne.symm⟩)
  · change eval p.rep (homogeneousComponent 3 f) = 0
    rw [← rep,(homogeneousComponent_mem 3 f).eval_smul,show eval d _ = 0 from (translated x).symm.trans hx.2,mul_zero]
  · change d ∈ K ∙ p.rep
    rw [span]; exact Submodule.mem_span_singleton_self _
  · change y-v ∈ K ∙ p.rep
    rwa [span]

private theorem integralCone_count_of_curves (aux : Claim.surfaceAndConicCovers) (curvesIn : CurveCountingInput)
    (K : Type) [Field K] [NumberField K] {A ε : ℝ} (hε : 0 < ε) (small : smallWeightSingletonEstimate K A ε) :
    ∃ C > (0:ℝ), ∀ (g : Poly (𝓞 K) 3) (v : Vec K 3) (B : ℝ),
      let f := MvPolynomial.map (algebraMap (𝓞 K) K) g
      2 ≤ B → g.totalDegree = 3 → smoothTop f → largeCoefficients f (B^A) →
      (∀ x, eval x f = eval (x-v) (homogeneousComponent 3 f)) → CardBound (zeroBox f B) (C*B^(1+ε)) := by
  obtain ⟨W,hW,weight⟩ := affineRuledCubic_largeWeight_of_curves aux curvesIn K ε hε
  obtain ⟨V,hV,moderate⟩ := affineCubic_moderateVertex_of_curves curvesIn.projective K ε hε
  obtain ⟨S,hS,span⟩ := affineCone_properDirectionSpace K
  obtain ⟨M,hM,many⟩ := affineCubic_repeatedGenerators_of_curves curvesIn.projective K
  obtain ⟨J,hJ,single⟩ := small
  let C := W+V+S+M+J+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro g v B f hB deg smooth coeff translated
  have pos : 0 < B := by linarith
  have unit : 1 ≤ B := by linarith
  have big : B ≤ B^(1+ε) := (Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le unit (by linarith))
  have scale : 0 ≤ B^(1+ε) := by positivity
  have degree : f.totalDegree = 3 := by
    simpa only [f,totalDegree,support_map_of_injective g RingOfIntegers.coe_injective] using deg
  let G := homogeneousComponent 3 f
  have top := smoothTernaryTop_geo degree smooth
  by_cases high : B ≤ weightedCoefficientHeight g B
  · exact (weight g B hB deg smooth high).weaken (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) scale)
  by_cases low : Height.mulHeight (Fin.snoc v 1) ≤ B^(1/2:ℝ)
  · apply ((moderate G top.1 top.irreducible v B hB low).weaken (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) scale)).subset
    exact fun x hx ↦ ⟨hx.1,(translated x).symm.trans hx.2⟩
  by_cases full : coneDirectionSpan f v B = ⊤
  · have one : CardBound ({v} : Set (Vec K 3)) 1 := ⟨Set.finite_singleton _,by simp⟩
    have b := (one.union (many G top.1 top.irreducible v B hB)).union
      (single g v B hB deg smooth coeff translated (lt_of_not_ge high) (lt_of_not_ge low) full)
    apply (b.subset (translatedCone_cover B translated)).weaken
    calc
      1+M*B+J*B^(1+ε) ≤ B^(1+ε)+M*B^(1+ε)+J*B^(1+ε) := by gcongr; exact unit.trans big
      _ = (1+M+J)*B^(1+ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) scale
  · have est := span G top.1 top.irreducible v _ full B unit
    apply (est.weaken ((mul_le_mul_of_nonneg_left big hS.le).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) scale))).subset
    exact fun x hx ↦ ⟨hx.1,Submodule.subset_span ⟨x,hx,rfl⟩,(translated x).symm.trans hx.2⟩

/-- The ruled affine cubic estimate reduces to the singleton-generator bound once the
other geometric and arithmetic cases have been covered. -/
theorem affineRuledCubic_of_singletons_and_curves (aux : Claim.surfaceAndConicCovers) (curvesIn : CurveCountingInput)
    (single : ∀ (K : Type) [Field K] [NumberField K] (A ε : ℝ), 1 ≤ A → 0 < ε → smallWeightSingletonEstimate K A ε) :
    Claim.affineRuledCubic := by
  intro K _ _ ε hε
  obtain ⟨L,hL,line⟩ := affineRuledCubic_singularLine K ε hε
  obtain ⟨A,D,hA,hD,model⟩ := affineTernaryCubic_boxModel K
  obtain ⟨C,hC,cones⟩ := integralCone_count_of_curves aux curvesIn K hε (single K A ε hA hε)
  let M := L+D+C
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro f deg top F cases B hB
  have pos : 0 < B := by linarith
  have scale : 0 ≤ B^(1+ε) := by positivity
  have lines (sg) := (line f deg top sg B hB).weaken (mul_le_mul_of_nonneg_right (show L ≤ M by dsimp [M]; linarith) scale)
  rcases cases with rank | sg
  · by_cases smooth : smoothTop f
    · obtain ⟨v,hv,_⟩ := smoothAffineCone_vertex deg smooth rank
      rcases model f B hB deg top with bounded | ⟨s,g,ns,eq,coeff⟩
      · have big : B ≤ B^(1+ε) := (Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le
          (by linarith) (by linarith))
        exact bounded.weaken ((mul_le_mul_of_nonneg_left big hD.le).trans
          (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) scale))
      let p := MvPolynomial.map (algebraMap (𝓞 K) K) g
      have degP : p.totalDegree = 3 := by rw [show p = s • f from eq]; simpa only [totalDegree,support_smul_eq ns] using deg
      have degG : g.totalDegree = 3 := by
        simpa only [p,totalDegree,support_map_of_injective g RingOfIntegers.coe_injective] using degP
      have smoothP : smoothTop p := by
        change singularCone (geometric (homogeneousComponent p.totalDegree p)) ⊆ {0}
        rw [degP,show p = s • f from eq]
        simpa [smoothTop,atInfinity,deg,geometric,smul_eq_C_mul,singularCone,ns] using smooth
      have translated (x : Vec K 3) : eval x p = eval (x-v) (homogeneousComponent 3 p) := by
        rw [show p = s • f from eq]
        simp only [smul_eq_C_mul,homogeneousComponent_C_mul,map_mul,eval_C,affineCone_translatedEquation deg hv x]
      have same : zeroBox p B = zeroBox f B := by ext x; simp [zeroBox,p,eq,smul_eq_C_mul,ns]
      rw [← same]
      exact (cones g v B hB degG smoothP (eq ▸ coeff) translated).weaken (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) scale)
    · exact lines (affineCone_singularBoundary deg top rank smooth)
  · exact lines sg

theorem affineRuledCubic_of_smallWeightSingletons (aux : Claim.surfaceAndConicCovers) (pub : Claim.publishedCounting)
    (single : ∀ (K : Type) [Field K] [NumberField K] (A ε : ℝ), 1 ≤ A → 0 < ε → smallWeightSingletonEstimate K A ε) :
    Claim.affineRuledCubic :=
  affineRuledCubic_of_singletons_and_curves aux (curveCountingInput_of_published pub) single

end DimensionGrowth
