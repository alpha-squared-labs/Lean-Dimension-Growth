/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.LargeDegreeHypersurfaceCover
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProductDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Binyamini–Cluckers–Kato, Theorem 4 (5), in the large-degree range.
Bézout is applied before counting the original projective points, so the
constant is uniform in the two cutting equations and their degrees. -/

public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

/-- A proper hypersurface section over K costs its degree product and
one power of B for each original cone dimension of the intersection. -/
theorem hypersurface_properSectionHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ), ∀ {δ r : ℕ} (F G : Poly K (n+2)) (B : ℝ),
      F.IsHomogeneous δ → Irreducible F → 2≤δ → G.IsHomogeneous r → 0<r → ¬F∣G → 1≤B →
      CardBound (atHeight (hypersurface F ∩ hypersurface G) B) (C*((r*δ:ℕ):ℝ)*B^n) := by
  obtain ⟨C,one,bound⟩ := geometricCover_uniformHeightBound K (n+2)
  refine ⟨C,one,?_⟩
  intro δ r F G B hom irr two g pos proper bOne
  let I := Ideal.span {F}
  have pi := projectiveIdeal_of_irreducibleForm hom irr two
  have deg := hypersurface_dimDegree hom irr.ne_zero (by omega : 0<δ)
  obtain ⟨pieces,total,good,cover⟩ := properSection_components I pi deg g (fun h ↦ proper (Ideal.mem_span_singleton.mp h)) pos
  apply bound _ K _ n (by omega) pieces total (fun v hv ↦
    ⟨(good v hv).2.1,(good v hv).2.2.2.2,(good v hv).2.2.2.1,(good v hv).2.2.1.le⟩) _ B bOne
  intro p hp
  have onF : p.rep∈zeroLocus K I := (show p∈idealPoints (Ideal.span {F}) by rw [idealPoints_span_form]; exact hp.1)
  have onG : p.rep∈zeroLocus K (Ideal.span {G}) := (show p∈idealPoints (Ideal.span {G}) by rw [idealPoints_span_form]; exact hp.2)
  have on : p.rep∈zeroLocus K (I⊔Ideal.span {G}) := by
    intro f hf
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hf
    rw [map_add,onF u hu,onG v hv,add_zero]
  exact (cover p.rep p.rep_ne_zero).mp on

/-- In the large-degree range, formula (5) holds for all K-irreducible
hypersurfaces, including geometrically reducible ones. -/
theorem largeDegreeHypersurface_count (K : Type) [Field K] [NumberField K] (n : ℕ) (dim : 0<n) :
    let D := 4*((n:ℝ)+1)*(n+2); let κ := (n*(n+2)+1)*(n+3)
    ∃ C≥(1:ℝ), ∀ {δ : ℕ} (F : Poly K (n+2)) (B : ℝ), F.IsHomogeneous δ → Irreducible F → 2≤B →
      D*(1+Real.log B)^n<δ →
      CardBound (atHeight (hypersurface F) B) (C*δ^2*B^n*(Real.log (3*B))^κ) := by
  intro D κ
  obtain ⟨U,uOne,sections⟩ := largeDegreeHypersurface_cover K n dim
  obtain ⟨V,vOne,count⟩ := hypersurface_properSectionHeight K n
  refine ⟨U*V,one_le_mul_of_one_le_of_one_le uOne vOne,?_⟩
  intro δ F B hom irr two high
  let L := 1+Real.log B
  have bOne : 1≤B := by linarith
  have lOne : 1≤L := le_add_of_nonneg_right (Real.log_nonneg bOne)
  have compare : L≤Real.log (3*B) := by
    rw [Real.log_mul (by norm_num : (3:ℝ)≠0) (zero_lt_one.trans_le bOne).ne']
    exact add_le_add ((Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le) le_rfl
  have dFour : (4:ℝ)≤D := by
    have nn := Nat.cast_nonneg n (α:=ℝ)
    dsimp only [D]
    nlinarith only [nn,sq_nonneg (n:ℝ)]
  have dTwo : 2≤δ := by
    have bound := (le_mul_of_one_le_right (by linarith only [dFour] : 0≤D) (one_le_pow₀ (n:=n) lOne)).trans_lt high
    exact_mod_cast (show (2:ℝ)≤δ by linarith only [bound,dFour])
  obtain ⟨cuts,num,forms,cover⟩ := sections F B hom irr.ne_zero two high
  let T (G : cuts) := atHeight (hypersurface F∩hypersurface G.val) B
  have part (G : cuts) : CardBound (T G) (V*(δ:ℝ)^2*B^n) := by
    obtain ⟨nz,degree⟩ := forms G.val G.property
    have proper : ¬F∣G.val := fun dvd ↦ (show ¬δ≤δ-1 by omega) ((hom.totalDegree irr.ne_zero).symm.trans_le
      ((totalDegree_le_of_dvd_of_isDomain dvd nz).trans degree.totalDegree_le))
    have small : (δ-1)*δ≤δ^2 := by simpa only [pow_two] using Nat.mul_le_mul_right δ (Nat.sub_le δ 1)
    exact (count F G.val B hom irr dTwo degree (by omega) proper bOne).weaken
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast small : (((δ-1)*δ:ℕ):ℝ)≤(δ:ℝ)^2)
        (zero_le_one.trans vOne)) (pow_nonneg (zero_le_one.trans bOne) _))
  have total := cardBound_of_finite_cover (atHeight (hypersurface F) B) T (fun p hp ↦ by
    obtain ⟨G,hG,on⟩ := cover p hp
    exact ⟨⟨G,hG⟩,⟨hp.1,on⟩,hp.2⟩) part
  rw [Fintype.card_coe] at total
  apply total.weaken
  have num' := num.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans lOne) compare κ) (zero_le_one.trans uOne))
  exact (mul_le_mul_of_nonneg_right num' (by positivity [zero_le_one.trans vOne,zero_le_one.trans bOne] :
    0≤V*(δ:ℝ)^2*B^n)).trans_eq (by ring)

/-- If a K-irreducible hypersurface splits geometrically, every original
point belongs to two distinct conjugate components. Their degree product
gives the degree-squared bound for every degree and every B ≥ 2. -/
theorem nongeometricHypersurface_count (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ), ∀ {δ : ℕ} (F : Poly K (n+2)) (B : ℝ),
      F.IsHomogeneous δ → Irreducible F → ¬Irreducible (geometric F) → 2≤δ → 2≤B →
      CardBound (atHeight (hypersurface F) B) (C*δ^2*B^n) := by
  obtain ⟨C,one,desc⟩ := conjugateIntersection_uniformHeight K (n+2)
  refine ⟨C,one,?_⟩
  intro δ F B hom irr splits dTwo bTwo
  have nz : geometric F≠0 :=
    (map_ne_zero_iff _ (map_injective _ (algebraMap K (Alg K)).injective)).mpr irr.ne_zero
  have notPrime : ¬primeGeometric (Ideal.span {F}) := by
    intro prime
    change (Ideal.map _ (Ideal.span {F})).IsPrime at prime
    rw [Ideal.map_span,Set.image_singleton] at prime
    exact splits ((Ideal.span_singleton_prime nz).mp prime).irreducible
  have descent := desc (Ideal.span {F}) n (projectiveIdeal_of_irreducibleForm hom irr dTwo)
    (hypersurface_dimDegree hom irr.ne_zero (by omega))
  simpa only [idealPoints_span_form] using (descent.2 notPrime).1 B bTwo

end DimensionGrowth
