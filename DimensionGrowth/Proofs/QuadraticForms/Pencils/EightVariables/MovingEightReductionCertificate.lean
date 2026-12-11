/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSpecializationTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization

/-! Quantitative good reduction for the geometric model in the moving-pencil count in eight
effective variables. The norm bound uses only the width of the original integral coefficients. The
geometric frame exists after every residue map avoiding this element. -/

public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.MovingEightSpecialization

theorem reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2 ≤ T → F.IsHomogeneous 3 →
      (∀ d, integralWidth (F.coeff d : K) T) →
      let f := map (algebraMap (𝓞 K) K) F
      effective f=8 → movingEight (geometric f) →
      ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm : ℝ) ≤ T^D ∧
        ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k), ρ z ≠ 0 →
          let G := map ρ F
          (geoForm 3 f → geoForm 3 G) ∧ effective G=8 ∧ movingEight (geometric G) := by
  let E := AffineTerms n 3
  let e := Fintype.equivFin E
  let p := Fintype.card E
  let P := affineFromCoefficients (fun i : E ↦ (X (e i) : Poly ℤ p))
  obtain ⟨U,models⟩ := reductionTests P
  obtain ⟨V,ranks⟩ := effectiveRank_reductionTests P
  obtain ⟨W,factors⟩ := affineIrreducibility_tests P 3 (by decide)
  let H := (U ∪ V) ∪ W
  obtain ⟨D,certificate⟩ := tests_normProduct K H
  refine ⟨D,?_⟩
  intro F T big hom width f full model
  let t (i : Fin p) := F.coeff (e.symm i).val
  let θ := (aeval t : Poly ℤ p →ₐ[ℤ] 𝓞 K).toRingHom
  have equation : map θ P=F := by
    rw [show P=_ from rfl,map_affineFromCoefficients]
    simpa [t,θ,Function.comp_def] using affineFromCoefficients_recover F hom.totalDegree_le
  obtain ⟨z,nz,sz,keep⟩ := certificate T t big (fun i ↦ width _)
  refine ⟨z,nz,sz,?_⟩
  intro k _ ρ good G
  let g := (algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)
  let h := (algebraMap k (Alg k)).comp ρ
  have original : map (g.comp θ) P = geometric f := by
    rw [←MvPolynomial.map_map,equation]; exact (MvPolynomial.map_map ..).symm
  have reduced : map (h.comp θ) P = geometric G := by
    rw [←MvPolynomial.map_map,equation]; exact (MvPolynomial.map_map ..).symm
  have same (v) (hv : v ∈ H) : (g.comp θ) v=0 ↔ (h.comp θ) v=0 := by
    change g (θ v)=0 ↔ algebraMap k (Alg k) (ρ (θ v))=0
    have inj : Function.Injective g := (algebraMap K (Alg K)).injective.comp RingOfIntegers.coe_injective
    rw [map_eq_zero_iff _ inj,map_eq_zero_iff _ (algebraMap k (Alg k)).injective]
    exact (keep (RingHom.ker ρ) good v hv).symm
  have irreducible := factors (Alg K) (Alg k) (g.comp θ) (h.comp θ)
    (fun a ha ↦ same _ (Finset.mem_union_right _ ha))
  rw [original,reduced] at irreducible
  have eqRank := ranks (Alg K) (Alg k) (g.comp θ) (h.comp θ)
    (fun a ha ↦ same _ (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
  rw [original,reduced] at eqRank
  have image := models (Alg K) (Alg k) (g.comp θ) (h.comp θ)
    (fun a ha ↦ same _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha)))
  rw [original,reduced] at image
  exact ⟨fun geo ↦ ⟨hom.map ρ,(irreducible ((geo.1.map _).totalDegree geo.2.ne_zero) geo.2).2⟩,
    (effective_baseChange (E:=Alg k) G).symm.trans (eqRank.symm.trans ((effective_baseChange (E:=Alg K) f).trans full)),
    image model⟩

end DimensionGrowth.MovingEightSpecialization
