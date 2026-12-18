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

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeSingletons
public import DimensionGrowth.Sharp.StrictModerate
public import DimensionGrowth.Sharp.StrictConeHigh
public import DimensionGrowth.Sharp.StrictSingleton
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.SmallWeightConeFrame
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.GoodPrimes
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import Mathlib.Tactic

/-! Exact endpoint. Adapted from AffineConeSingletons. -/
@[expose] public noncomputable section
open Filter NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpCut

open Module
variable {K : Type} [Field K] [NumberField K]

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

theorem cone (aux : Claim.surfaceAndConicCovers) (curvesIn : CurveCountingInput)
    (K : Type) [Field K] [NumberField K] {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > (0:ℝ), ∀ (g : Poly (𝓞 K) 3) (v : Vec K 3) (B : ℝ),
      let f := MvPolynomial.map (algebraMap (𝓞 K) K) g
      2 ≤ B → g.totalDegree = 3 → smoothTop f → largeCoefficients f (B^A) →
      (∀ x, eval x f = eval (x-v) (homogeneousComponent 3 f)) → CardBound (zeroBox f B) (C*B) := by
  obtain ⟨W,hW,weight⟩ := weighted aux K
  obtain ⟨V,hV,moderate⟩ := moderate curvesIn.projective K
  obtain ⟨S,hS,span⟩ := affineCone_properDirectionSpace K
  obtain ⟨M,hM,many⟩ := affineCubic_repeatedGenerators_of_curves curvesIn.projective K
  obtain ⟨J,hJ,single⟩ := single (goodReduction_of_primeIdealEstimates numberFieldPrimeEstimates) K (smallWeightCone_frame K A hA)
  simp only [add_zero,Real.rpow_one] at single
  let C := W+V+S+M+J+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro g v B f hB deg smooth coeff translated
  have pos : 0 < B := by linarith
  have unit : 1 ≤ B := by linarith
  have big : B ≤ B := le_rfl
  have scale : 0 ≤ B := by positivity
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
      1+M*B+J*B ≤ B+M*B+J*B := by gcongr
      _ = (1+M+J)*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) scale
  · have est := span G top.1 top.irreducible v _ full B unit
    apply (est.weaken ((mul_le_mul_of_nonneg_left big hS.le).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) scale))).subset
    exact fun x hx ↦ ⟨hx.1,Submodule.subset_span ⟨x,hx,rfl⟩,(translated x).symm.trans hx.2⟩

end DimensionGrowth.SharpCut
