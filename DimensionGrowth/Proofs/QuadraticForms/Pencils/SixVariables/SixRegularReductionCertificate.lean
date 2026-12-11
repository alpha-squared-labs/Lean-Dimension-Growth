/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularGroundPencil
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSpecializationTests

/-! Quantitative good reduction for the regular six-variable pencil in the six-variable regular-pencil count.
The norm bound uses only the width of the original integral coefficients.
The geometric frame exists after every residue map avoiding this element. -/

public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SixRegular

theorem geometricCertificateAt (m : ℕ) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2 ≤ T → F.IsHomogeneous 3 →
      (∀ d, integralWidth (F.coeff d : K) T) →
      let f := map (algebraMap (𝓞 K) K) F
      effective f=(m+2) → geoModelAt m (geometric f) →
      ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm : ℝ) ≤ T^D ∧
        ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k), ρ z ≠ 0 →
          let G := map ρ F
          (geoForm 3 f → geoForm 3 G) ∧ effective G=(m+2) ∧ geoModelAt m (geometric G) := by
  let E := AffineTerms n 3
  let e := Fintype.equivFin E
  let p := Fintype.card E
  let P := affineFromCoefficients (fun i : E ↦ (X (e i) : Poly ℤ p))
  obtain ⟨U,models⟩ := reductionTestsAt m P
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

/-- For any fixed number field the original integral coefficients give a
single element of bounded norm. At each residue map avoiding it, geometric
irreducibility and effective rank persist and the regular pencil is presented
over that very residue field in the original coordinates. -/
theorem reductionCertificateAt (m : ℕ) (hm : 5≤m) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T →
      (∀ d, integralWidth (F.coeff d : K) T) →
      let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → pencilCase f m Pencil.regular →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm : ℝ)≤T^D ∧
        ∀ (k : Type) [Field k] [Fintype k] (ρ : 𝓞 K →+* k),ρ z≠0 → m<ringChar k →
          let G := map ρ F
          geoForm 3 G ∧ effective G=(m+2) ∧
            ∃ Q : Pencil k m,Q.hasModel G ∧ Q.regular ∧ Q.minRank 3 ∧
              ∀ t,t≠0 → 3≤(MovingEightPair.geometricMember Q t).rank := by
  obtain ⟨D,cert⟩ := geometricCertificateAt m K n
  refine ⟨D,?_⟩
  intro F T big width f geo branch
  obtain ⟨P,eff,model,minRank,reg⟩ := branch
  obtain ⟨z,nz,bound,keep⟩ := cert F T big (IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1)
    width eff ⟨P,model,minRank,reg⟩
  refine ⟨z,nz,bound,?_⟩
  intro k _ _ ρ good char G
  obtain ⟨geom,rank,A,modelA,minA,regA⟩ := keep k ρ good
  exact ⟨geom geo,rank,RegularPencil.residueModel hm char (geom geo) ⟨A,rank,modelA,minA,regA⟩⟩

theorem geometricCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2 ≤ T → F.IsHomogeneous 3 →
      (∀ d, integralWidth (F.coeff d : K) T) →
      let f := map (algebraMap (𝓞 K) K) F
      effective f=8 → geoModel (geometric f) →
      ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm : ℝ) ≤ T^D ∧
        ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k), ρ z ≠ 0 →
          let G := map ρ F
          (geoForm 3 f → geoForm 3 G) ∧ effective G=8 ∧ geoModel (geometric G) :=
  geometricCertificateAt 6 K n

theorem reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T →
      (∀ d, integralWidth (F.coeff d : K) T) →
      let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → pencilCase f 6 Pencil.regular →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm : ℝ)≤T^D ∧
        ∀ (k : Type) [Field k] [Fintype k] (ρ : 𝓞 K →+* k),ρ z≠0 → 6<ringChar k →
          let G := map ρ F
          geoForm 3 G ∧ effective G=8 ∧
            ∃ Q : Pencil k 6,Q.hasModel G ∧ Q.regular ∧ Q.minRank 3 ∧
              ∀ t,t≠0 → 3≤(MovingEightPair.geometricMember Q t).rank :=
  reductionCertificateAt 6 (by decide) K n

end DimensionGrowth.SixRegular
