/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.CoefficientCutoff
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeAffineLines
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import Mathlib.Tactic

/-! Every point of a geometrically integral plane section is a nonvertex point. All constants in the point estimate are uniform
even when the plane varies. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.SharpSurface
variable {K : Type} [Field K] [NumberField K] {n δ : ℕ} {F : Poly K n}
    {L : Vec K 3 →ₗ[K] Vec K n}

theorem nonvertex (hd : 2 ≤ δ) (geo : geoForm δ (linearPullback L F))
    (p : Point K n) (hp : p ∈ linearPoints (LinearMap.range L)) : polar F p.rep ≠ 0 := by
  obtain ⟨x,hx⟩ : ∃ x, L x = p.rep := hp
  intro zero
  let G := linearPullback L F
  have pg : polar G x = 0 := by
    dsimp only [G]
    rw [polar_linearPullback,hx,zero,map_zero]
  let ι := algebraMap K (Alg K)
  have vGeometric : ι ∘ x ∈ vertex (geometric G) := by
    change polar (geometric G) (ι ∘ x)=0
    have mapped : geometric (polar G x)=polar (geometric G) (ι ∘ x) := by
      simp only [geometric,polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map,ι,Function.comp_def]
    rw [←mapped,pg]
    exact map_zero _
  have vz := integralTernaryForm_noVertex (geo.1.map ι) geo.2 hd vGeometric
  have z : x = 0 := funext fun i ↦ ι.injective ((congrFun vz i).trans ι.map_zero.symm)
  exact p.rep_ne_zero (by rw [←hx,z,map_zero])

theorem changeBasis (inj : Function.Injective L) (geo : geoForm δ (linearPullback L F))
    (b : Basis (Fin 3) K (LinearMap.range L)) :
    geoForm δ (linearPullback (frameEmbedding b) F) := by
  let e := (LinearEquiv.ofInjective L inj).trans b.equivFun
  refine surjectiveQuotient_geoForm e.toLinearMap e.surjective geo (fun x ↦ ?_)
  rw [eval_linearPullback,eval_linearPullback]
  have eq : frameEmbedding b (e.toLinearMap x) = L x := by
    change (b.equivFun.symm (b.equivFun (LinearEquiv.ofInjective L inj x))).val = L x
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [eq]

theorem count (K : Type) [Field K] [NumberField K] (n δ : ℕ) (hd : 2 ≤ δ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n), F.IsHomogeneous δ →
      ∀ L : Vec K 3 →ₗ[K] Vec K n, Function.Injective L → geoForm δ (linearPullback L F) →
      ∀ B ≥ (2:ℝ), CardBound (atHeight (hypersurface F ∩ linearPoints L.range) B)
        (C * B^(2/(δ:ℝ))) := by
  obtain ⟨c,hc,frames⟩ := minimumFrame_sectionTransfer K n 3 (by decide)
  obtain ⟨a,ha,curves⟩ := fixedDegreePlaneCurve_count K δ hd
  let D := max 1 c
  have one : 1 ≤ D := le_max_left ..
  have pos := zero_lt_one.trans_le one
  refine ⟨a*D^(2/(δ:ℝ)),by positivity,?_⟩
  intro F hom L inj good B hb
  have bp : 0 < B := by linarith
  have rank : finrank K L.range = 3 :=
    (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun K)
  obtain ⟨b,_,transfer⟩ := frames L.range rank
  let G := linearPullback (frameEmbedding b) F
  have est := curves G (changeBasis inj good b) (D*B)
    (hb.trans (le_mul_of_one_le_left bp.le one))
  have μ := relMinimum_one_le L.range (by decide : 1 ≤ 1) (by omega)
  have inner : CardBound (atHeight (hypersurface G ∩ Set.univ) (c*B/relMinimum L.range 1))
      (a*(D*B)^(2/(δ:ℝ))) :=
    est.subset (fun _ h ↦ ⟨h.1.1,h.2.trans ((div_le_self (by positivity) μ).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) bp.le))⟩)
  have outer := transfer F δ hom Set.univ B _ inner
  refine (outer.subset (fun q (h : q ∈ atHeight (hypersurface F ∩ linearPoints L.range) B) ↦
    ⟨⟨h.1.1,h.1.2,Set.mem_univ _⟩,h.2⟩)).weaken ?_
  rw [Real.mul_rpow pos.le bp.le,mul_assoc]

end DimensionGrowth.SharpSurface
