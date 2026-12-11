/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ConicBaseGoodReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.MaximalLinearConicHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseGoodReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization

/-! Good reduction for four quadratic outputs through a marked plane conic. The marked plane and
reduced conic need only be geometric. Both the presentation and the singular codimension
specialize at primes outside one ideal of polynomially bounded norm. -/
public noncomputable section
open Module MvPolynomial NumberField
namespace DimensionGrowth.PlaneConicFour

private theorem markedOutputTests :
    NormalOutputTests 4 4 (fun _ _ M ↦ M.vanishesOnPlaneConic 2 ∧ ¬containsPlane M.base) := by
  classical
  intro R _ Q
  obtain ⟨V,conic⟩ := markedConic_outputTests 4 2 R Q
  obtain ⟨W,plane⟩ := planeBase_outputTests 4 R Q
  refine ⟨V∪W,?_⟩
  intro k l _ _ _ _ α β same M N before after shape
  exact ⟨conic k l α β (fun v hv ↦ same v (Finset.mem_union_left _ hv)) M N before after shape.1,
    fun hit ↦ shape.2 (plane l k β α (fun w hw ↦ (same w (Finset.mem_union_right _ hw)).symm)
      N M after before hit)⟩

/-- After the common-plane case of the count with a plane in the base, specialize the chosen
marked conic and the absence of a common plane in the same frame. -/
theorem reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ,∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T → F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → singularCodim g 3 →
      geomNormal g 4 4 (fun M ↦ M.vanishesOnPlaneConic 2 ∧ ¬containsPlane M.base) →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧
        ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k),ρ z≠0 → geoForm 3 (map ρ F) ∧ effective (map ρ F)=8 ∧
          singularCodim (map ρ F) 3 ∧
          geomNormal (map ρ F) 4 4 (fun M ↦ M.vanishesOnPlaneConic 2 ∧ ¬containsPlane M.base) := by
  obtain ⟨a,frame⟩ := normalPresentation_outputCertificate K n 4 4 _ markedOutputTests
  obtain ⟨b,geometry⟩ := cubicGeometry_reductionCertificate K n
  refine ⟨a+b,?_⟩
  rintro F T big hom width g geo singular ⟨M,pres,shape⟩
  have effective := (fourOutputConic_effective_and_noFive (F:=g) ⟨singular,M,pres,shape.1⟩).1
  obtain ⟨d,dim,cod⟩ := singular
  obtain ⟨u,nu,hu,keep⟩ := frame F T big hom width geo M pres
  obtain ⟨v,nv,hv,spec⟩ := geometry F T big hom.totalDegree_le (fun i _ ↦ width i)
  refine ⟨u*v,mul_ne_zero nu nv,?_,?_⟩
  · rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,pow_add]
    exact mul_le_mul hu hv (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  rintro k _ ρ good
  rw [map_mul,mul_ne_zero_iff] at good
  obtain ⟨geo',rank,N,presN,_,mark⟩ := keep k ρ good.1
  exact ⟨geo',rank.trans effective,⟨d,((spec k ρ good.2).2).trans dim,cod⟩,N,presN,mark shape⟩

end DimensionGrowth.PlaneConicFour
