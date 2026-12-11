/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollAdaptedModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollRelationTests
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization

/-! Simultaneous good reduction of the ternary cubic-image case. The
certificate is an algebraic integer in the original number field. Its norm
is bounded using the original coefficients and ambient dimension. -/
public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SingleLineCubicScroll

private theorem markedRelationTests (rel : NormalOutputTests 4 4 (fun _ _ M ↦ CubicRelation M)) :
    NormalOutputTests 4 4 (fun _ _ M ↦ adaptedTernary M ∧ CubicRelation M) := by
  intro R _ Q
  obtain ⟨A,mark⟩ := adaptedTernary_outputTests R Q
  obtain ⟨B,keep⟩ := rel R Q
  refine ⟨A ∪ B,?_⟩
  intro k l _ _ _ _ α β same M N old new h
  exact ⟨mark k l α β (fun c hc ↦ same c (Finset.mem_union_left _ hc)) M N old new h.1,
    keep k l α β (fun c hc ↦ same c (Finset.mem_union_right _ hc)) M N old new h.2⟩

/-- One avoidance certificate preserves both the codimension-three singular
cone and the cubic-image normal presentation in every residue field. -/
theorem reductionCertificateWithEffective (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T → F.IsHomogeneous 3 →
      (∀ i, integralWidth (F.coeff i : K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → (singularCodim g 3 ∧ geomNormal g 4 4 NormalForms.singleLineCubicImage) →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (l : Type) [Field l]
        (ρ : 𝓞 K →+* l),ρ z≠0 → geoForm 3 (map ρ F) ∧ effective (map ρ F)=effective g ∧ singularCodim (map ρ F) 3 ∧
          geomNormal (map ρ F) 4 4 NormalForms.singleLineCubicImage := by
  obtain ⟨a,frame⟩ := normalPresentation_outputCertificate K n 4 4 _ (markedRelationTests relationOutputTests)
  obtain ⟨b,geometry⟩ := cubicGeometry_reductionCertificate K n
  refine ⟨a+b,?_⟩
  rintro F T big hom width g geo ⟨⟨d,dim,expected⟩,M,present,shape⟩
  obtain ⟨N,present,adapted,relation⟩ := exists_adaptedModel (geometric g) M present shape
  obtain ⟨u,nu,hu,keep⟩ := frame F T big hom width geo N present
  obtain ⟨v,nv,hv,cone⟩ := geometry F T big hom.totalDegree_le (fun i _ ↦ width i)
  refine ⟨u*v,mul_ne_zero nu nv,?_,?_⟩
  · rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,pow_add]
    exact mul_le_mul hu hv (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  intro l _ ρ good
  rw [map_mul,mul_ne_zero_iff] at good
  obtain ⟨geo',eff,O,pres,_,mark⟩ := keep l ρ good.1
  obtain ⟨adapted',relation'⟩ := mark ⟨adapted,relation⟩
  exact ⟨geo',eff,⟨d,((cone l ρ good.2).2).trans dim,expected⟩,O,pres,cubicImage_of_adapted O adapted' relation'⟩

/-- The certificate in the interface for two-prime box estimates. -/
theorem reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T → F.IsHomogeneous 3 →
      (∀ i, integralWidth (F.coeff i : K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → (singularCodim g 3 ∧ geomNormal g 4 4 NormalForms.singleLineCubicImage) →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (l : Type) [Field l]
        (ρ : 𝓞 K →+* l),ρ z≠0 → geoForm 3 (map ρ F) ∧ singularCodim (map ρ F) 3 ∧
          geomNormal (map ρ F) 4 4 NormalForms.singleLineCubicImage := by
  obtain ⟨D,cert⟩ := reductionCertificateWithEffective K n
  refine ⟨D,?_⟩
  intro F T big hom width g geo family
  obtain ⟨z,nz,norm,keep⟩ := cert F T big hom width geo family
  exact ⟨z,nz,norm,fun l _ ρ good ↦ ⟨(keep l ρ good).1,(keep l ρ good).2.2⟩⟩

end DimensionGrowth.SingleLineCubicScroll
