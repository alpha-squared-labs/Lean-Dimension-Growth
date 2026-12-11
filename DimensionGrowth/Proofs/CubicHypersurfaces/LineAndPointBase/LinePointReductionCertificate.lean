/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointOutputTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LineAndPointsGenericFinite
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization

/-! One algebraic integer retains the original line, a nonempty finite set of
geometric exterior points, generic finiteness, geometric integrality and
singular codimension three in the original number of variables. -/
public noncomputable section
open Module MvPolynomial NumberField
namespace DimensionGrowth.LinePoint

private theorem certificateOfTests {f : ℕ} (P : (k : Type) → [Field k] → NormalForms k 4 f → Prop)
    (tests : NormalOutputTests 4 f P) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T → F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → (singularCodim g 3 ∧ geomNormal g 4 f (P (Alg K))) →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (l : Type) [Field l]
        (ρ : 𝓞 K →+* l),ρ z≠0 → let G := map ρ F
          geoForm 3 G ∧ effective G=effective g ∧ singularCodim G 3 ∧ geomNormal G 4 f (P (Alg l)) := by
  obtain ⟨a,frame⟩ := normalPresentation_outputCertificate K n 4 f _ tests
  obtain ⟨b,geometry⟩ := cubicGeometry_reductionCertificate K n
  refine ⟨a+b,?_⟩
  rintro F T big hom width g geo ⟨⟨d,dim,expected⟩,M,present,shape⟩
  obtain ⟨u,nu,hu,keep⟩ := frame F T big hom width geo M present
  obtain ⟨v,nv,hv,cone⟩ := geometry F T big hom.totalDegree_le (fun i _ ↦ width i)
  refine ⟨u*v,mul_ne_zero nu nv,?_,?_⟩
  · rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,pow_add]
    exact mul_le_mul hu hv (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  intro l _ ρ good
  rw [map_mul,mul_ne_zero_iff] at good
  obtain ⟨geo',eff,N,pres,_,mark⟩ := keep l ρ good.1
  exact ⟨geo',eff,⟨d,((cone l ρ good.2).2).trans dim,expected⟩,N,pres,mark shape⟩

theorem reductionCertificate (K : Type) [Field K] [NumberField K] (n f : ℕ) (four : 4≤f) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T → F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → (singularCodim g 3 ∧ geomNormal g 4 f fun M ↦ lineAndPoints M.base) →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (l : Type) [Field l]
        (ρ : 𝓞 K →+* l),ρ z≠0 → let G := map ρ F
          geoForm 3 G ∧ effective G=effective g ∧ singularCodim G 3 ∧ geomNormal G 4 f (fun M ↦ lineAndPoints M.base ∧ M.genericallyFinite) := by
  obtain ⟨d,cert⟩ := certificateOfTests _ (outputTests f) K n
  refine ⟨d,?_⟩
  rintro F T big hom width g geo ⟨cod,M,pres,shape⟩
  exact cert F T big hom width geo ⟨cod,M,pres,shape,lineAndPoints_genericallyFinite M four shape⟩

theorem reductionCertificate_of_small (K : Type) [Field K] [NumberField K] (n f : ℕ) (four : 4≤f) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T → F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → (singularCodim g 3 ∧ geomNormal g 4 f fun M ↦ lineAndPoints M.base ∧ ∀ y≠0,affineDim (M.fiber y)≤1) →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (l : Type) [Field l]
        (ρ : 𝓞 K →+* l),ρ z≠0 → let G := map ρ F
          geoForm 3 G ∧ effective G=effective g ∧ singularCodim G 3 ∧ geomNormal G 4 f (fun M ↦ lineAndPoints M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1) := by
  obtain ⟨d,cert⟩ := certificateOfTests _ (smallOutputTests f) K n
  refine ⟨d,?_⟩
  rintro F T big hom width g geo ⟨cod,M,pres,shape,small⟩
  exact cert F T big hom width geo ⟨cod,M,pres,shape,lineAndPoints_genericallyFinite M four shape,small⟩

end DimensionGrowth.LinePoint
