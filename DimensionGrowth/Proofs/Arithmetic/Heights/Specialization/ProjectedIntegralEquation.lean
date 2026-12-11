/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.SpecialFibreProjection
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! Choose a plane equation primitive at the counting prime, in the
same scalar class as the actual image equation. Its affine chart has
full generic degree and geometrically irreducible equation. -/

public noncomputable section
open NumberField MvPolynomial
namespace DimensionGrowth

theorem firstChart_degree_of_irreducible {k : Type} [Field k] [Infinite k] {n e : ℕ}
    {F : Poly k (n+1)} (hom : F.IsHomogeneous e) (irr : Irreducible F) (degree : 2 ≤ e) :
    (firstChart 1 F).totalDegree = e := by
  let f := firstChart 1 F
  obtain ⟨le,recover⟩ := homogenized_firstChart hom
  apply le.antisymm
  by_contra! low
  have div : X 0 ∣ F := by
    rw [← recover,homogenized]
    apply Finset.dvd_sum
    intro t ht
    by_cases lt : t < e
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    · have z := homogeneousComponent_eq_zero (φ := f) (n := t) (by dsimp [f]; omega)
      simp only [f] at z
      simp [z]
  obtain ⟨H,eq⟩ := div
  have nonunit : ¬IsUnit (X (0:Fin (n+1)) : Poly k (n+1)) := fun h ↦ by
    have z := (isUnit_iff_totalDegree_of_isReduced.mp h).2
    simp at z
  have unit := (irr.isUnit_or_isUnit eq).resolve_left nonunit
  have upper := totalDegree_mul (X (0:Fin (n+1)) : Poly k (n+1)) H
  rw [← eq,hom.totalDegree irr.ne_zero,totalDegree_X,(isUnit_iff_totalDegree_of_isReduced.mp unit).2] at upper
  omega

theorem integralFirstChart_map {R : Type*} {k : Type} [CommRing R] [Field k] (φ : R →+* k) {n : ℕ}
    (H : Poly R (n+1)) : map φ (aeval (Fin.cons (1:Poly R n) X) H) = firstChart 1 (map φ H) := by
  let v : Fin (n+1) → Poly R n := Fin.cons 1 X
  have eq := map_aeval_eq_aeval_map φ (map (σ := Fin n) φ) (by ext; simp) H v
  have vals : (map φ) ∘ v = Fin.cons (C (1:k)) X := by
    funext i; cases i using Fin.cases <;> simp [v]
  change map φ (aeval v H) = aeval (Fin.cons (C (1:k)) X) (map φ H)
  exact eq.trans (congrArg (fun w : Fin (n+1) → Poly k n ↦ aeval w (map φ H)) vals)

/-- Normalize at P before reducing. The reduced affine equation stays
nonzero even when its degree drops. The affine equation used for the box,
the homogeneous equation used on the special fibre, and the generic
equation used for rational descent therefore describe the same projection. -/
theorem projectedCurve_integralEquation {K k : Type} [Field K] [NumberField K] [Field k] [Fintype k]
    (red : Integers K →+* k) (sur : Function.Surjective red) (I : Ideal (Poly K 4)) (u : ℤ × ℤ)
    (G : Poly K 3) {e : ℕ} (lo : 2 ≤ e) (hG : geoForm e G)
    (rel : G ∈ RingHom.ker (projectionMap I (boundaryCentreMatrix u)))
    (projection : projectionGeometry I (boundaryCentreMatrix u) G) :
    ∃ (H : Poly (Integers K) 3) (g : Poly (Integers K) 2),
      let φ := algebraMap (Integers K) K
      let F := map φ H
      H.IsHomogeneous e ∧ F ∈ RingHom.ker (projectionMap I (boundaryCentreMatrix u)) ∧
      projectionGeometry I (boundaryCentreMatrix u) F ∧ g.totalDegree = e ∧
      Irreducible (geometric (map φ g)) ∧ map red g ≠ 0 ∧
      map red g = firstChart 1 (map red H) ∧ map φ g = firstChart 1 F ∧
      homogenized (map φ g) e = F ∧ ∃ a : K, a ≠ 0 ∧ F = C a*G := by
  let P := RingHom.ker red
  let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective red sur
  obtain ⟨H,a,na,eq,hom,m,unit⟩ := primePrimitiveForm G hG.1 hG.irreducible.ne_zero P (NeZero.ne P)
  let g : Poly (Integers K) 2 := aeval (Fin.cons 1 X) H
  let φ := algebraMap (Integers K) K
  let F := map φ H
  have image : F = C a*G := eq
  have ir : Irreducible (geometric F) := by
    have factor : geometric F = C (algebraMap K (Alg K) a)*geometric G := by simp [image,geometric]
    exact factor ▸ (irreducible_isUnit_mul (((map_ne_zero _).mpr na).isUnit.map C)).mpr hG.2
  have form : geoForm e F := ⟨hom.map φ,ir⟩
  have same : projectionGeometry I (boundaryCentreMatrix u) F := by
    refine ⟨projection.1,projection.2.1.trans ?_,projection.2.2⟩
    ext x
    simp [geometric,image,na]
  have aff : map φ g = firstChart 1 F := integralFirstChart_map φ H
  have deg := firstChart_degree_of_irreducible form.1 form.irreducible lo
  have gdeg : g.totalDegree = e := by
    rw [← aff] at deg
    simpa only [φ,totalDegree,support_map_of_injective _ RingOfIntegers.coe_injective] using deg
  have geo : geometric (map φ g) = firstChart 1 (geometric F) := by
    rw [aff,geometric,firstChart_map,map_one]; rfl
  have gIr := firstChart_irreducible (form.1.map (algebraMap K (Alg K))) ir (by omega)
    (firstChart_degree_of_irreducible (form.1.map _) ir lo)
  have reduced : map red g = firstChart 1 (map red H) := integralFirstChart_map red H
  have nz : geometric (map red H) ≠ 0 := by
    apply (map_ne_zero_iff _ (map_injective _ (algebraMap k (Alg k)).injective)).mpr
    intro z; apply unit
    rw [RingHom.mem_ker,← coeff_map,z]; rfl
  have affineNZ : map red g ≠ 0 := by
    intro z
    have h : firstChart 1 (geometric (map red H)) = 0 := by
      simpa only [geometric,reduced,firstChart_map,map_one,map_zero] using congrArg (map (algebraMap k (Alg k))) z
    have recover := (homogenized_firstChart ((hom.map red).map (algebraMap k (Alg k)))).2
    change homogenized (firstChart 1 (geometric (map red H))) e = geometric (map red H) at recover
    exact nz (by simpa [h,homogenized] using recover.symm)
  have relation : F ∈ RingHom.ker (projectionMap I (boundaryCentreMatrix u)) :=
    image ▸ (RingHom.ker _).mul_mem_left _ rel
  refine ⟨H,g,hom,relation,same,gdeg,geo ▸ gIr,affineNZ,reduced,aff,?_,a,na,image⟩
  rw [aff,(homogenized_firstChart form.1).2]

end DimensionGrowth
