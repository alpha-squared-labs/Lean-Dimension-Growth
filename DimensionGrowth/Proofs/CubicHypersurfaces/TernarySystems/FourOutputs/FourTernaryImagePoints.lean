/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernaryImageEquation
import DimensionGrowth.Proofs.Algebra.FieldExtensions.Descent
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
public import DimensionGrowth.Statements.Cubics

/-! Count projective normals in the image of four ternary quadrics.
The height and all coefficients are over the same fixed number field.
The cubic input here is the published bound for cubic hypersurfaces. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- Nonzero projective values of the four-output ternary map. -/
def ternaryQuadricOutputPoints {k : Type} [Field k] (Q : Fin 4 → Poly k 3) : Set (Point k 4) :=
  {p | ∃ (x : Vec k 3) (a : k), a≠0 ∧ (fun i ↦ eval x (Q i))=a • p.rep}

private theorem imageSurface_count (pub : Claim.publishedCounting) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] :
    ∃ C>(0:ℝ), ∀ (d : ℕ) (P : Poly K 4), 2≤d → d≤8 → P.IsHomogeneous d → Irreducible P →
      ∀ B≥(2:ℝ), CardBound (atHeight (hypersurface P) B) (C*B^(5/2:ℝ)) := by
  obtain ⟨c,κ,pc,_,hypers⟩ := pub K 3 (by decide)
  obtain ⟨q,pq,quadric⟩ := quad K 4 (1/2) (by norm_num)
  obtain ⟨L,pL,logs⟩ := logPower_height_bound κ (by norm_num : 0<(1/4:ℝ))
  obtain ⟨s,desc⟩ := hypersurface_conjugateIntersection K 4 2
  let C := max (max q s) (64*c*L)
  have qle : q≤C := (le_max_left ..).trans (le_max_left ..)
  have sle : s≤C := (le_max_right ..).trans (le_max_left ..)
  have cle : 64*c*L≤C := le_max_right ..
  refine ⟨C,pq.trans_le qle,?_⟩
  intro d P low high hom irr B big
  have bp : 0<B := by linarith
  have one : 1≤B := by linarith
  by_cases two : d=2
  · subst d
    by_cases geo : Irreducible (geometric P)
    · have count := quadric P ⟨hom,geo⟩ B big
      norm_num at count
      exact count.weaken (mul_le_mul_of_nonneg_right qle (by positivity))
    · have degree := hypersurface_dimDegree (d:=2) hom irr.ne_zero (by decide)
      have descent := desc P 2 irr.ne_zero hom (projectiveIdeal_of_irreducibleForm hom irr (by decide)) degree
      have fails : ¬primeGeometric (Ideal.span {P}) := by
        intro prime
        change (Ideal.map _ (Ideal.span {P})).IsPrime at prime
        rw [Ideal.map_span,Set.image_singleton] at prime
        have nz : geometric P≠0 := (map_ne_zero_iff _ (map_injective _ (algebraMap K (Alg K)).injective)).mpr irr.ne_zero
        exact geo ((Ideal.span_singleton_prime nz).mp prime).irreducible
      have count := (descent.2 fails).1 B big
      rw [idealPoints_span_form] at count
      refine count.weaken ((mul_le_mul_of_nonneg_right sle (sq_nonneg B)).trans ?_)
      rw [← Real.rpow_two]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) (pq.trans_le qle).le
  have trade (e : ℝ) (le : e≤9/4) :
      B^e*(Real.log (3*B))^κ ≤ L*B^(5/2:ℝ) := calc
    _ ≤ B^e*(L*B^(1/4:ℝ)) := mul_le_mul_of_nonneg_left (logs B big) (by positivity)
    _ = L*B^(e+1/4) := by rw [Real.rpow_add bp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by linarith)) pL.le
  by_cases three : d=3
  · subst d
    have count := (hypers P 3 B hom irr big).2 rfl
    have t : (3:ℝ)-2+2/Real.sqrt 3≤9/4 := by
      have root : 0<Real.sqrt 3 := Real.sqrt_pos_of_pos (by norm_num)
      have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
      have h : (8/5:ℝ)≤Real.sqrt 3 := by nlinarith
      have frac : 2/Real.sqrt 3≤5/4 := (div_le_iff₀ root).mpr (by linarith)
      linarith
    refine count.weaken ?_
    push_cast
    rw [mul_assoc]
    calc
      _ ≤ c*(L*B^(5/2:ℝ)) := mul_le_mul_of_nonneg_left (trade _ t) pc.le
      _ ≤ (64*c*L)*B^(5/2:ℝ) := by nlinarith [mul_nonneg (mul_nonneg pc.le pL.le) (Real.rpow_nonneg bp.le (5/2:ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_right cle (by positivity)
  have count := (hypers P d B hom irr big).1 (by omega)
  refine count.weaken ?_
  have dr : (d:ℝ)≤8 := by exact_mod_cast high
  have ds : (d:ℝ)^2≤64 := by nlinarith [sq_nonneg (8-(d:ℝ)),mul_nonneg (sub_nonneg.mpr dr) (show 0≤8+(d:ℝ) by positivity)]
  have bound := trade 2 (by norm_num)
  rw [Real.rpow_two] at bound
  norm_num at ⊢
  rw [mul_assoc (c*(d:ℝ)^2)]
  calc
    _ ≤ (c*(d:ℝ)^2)*(L*B^(5/2:ℝ)) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ ≤ (c*64)*(L*B^(5/2:ℝ)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ds pc.le) (by positivity)
    _ = (64*c*L)*B^(5/2:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cle (by positivity)

/-- The projective image has at most C(K) J^{5/2} rational directions
of relative height at most 2J. The constant is uniform in the four
quadrics and all their coefficients. -/
theorem fourTernary_outputPointCount (pub : Claim.publishedCounting) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] :
    ∃ C>(0:ℝ), ∀ (Q : Fin 4 → Poly K 3), (∀ i,(Q i).IsHomogeneous 2) → LinearIndependent K Q →
      ∀ J≥(1:ℝ), CardBound (atHeight (ternaryQuadricOutputPoints Q) (2*J)) (C*J^(5/2:ℝ)) := by
  obtain ⟨c,pc,count⟩ := imageSurface_count pub quad K
  refine ⟨c*2^(5/2:ℝ),by positivity,?_⟩
  intro Q quadratic indep J big
  obtain ⟨d,P,lo,hi,hom,irr,_,van⟩ := fourTernary_outputEquation Q quadratic indep
  have bound := count d P lo hi hom irr (2*J) (by linarith)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by linarith : 0≤J),← mul_assoc] at bound
  apply CardBound.subset bound
  rintro p ⟨⟨x,a,na,eq⟩,height⟩
  have zero := van x
  rw [eq,hom.eval_smul] at zero
  exact ⟨(mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ na),height⟩

end DimensionGrowth
