/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoHessianRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization

/-! Simultaneous specialization in the original coefficients of the four specified quadratic
outputs of the single-line count with surface image and the dimension of the singular cone. -/

public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SingleLineOrdinaryRuling

theorem rankTwo_outputTests : NormalOutputTests 4 4 (fun k _ M ↦ M.outputs=rankTwoForms k) := by
  intro R _ Q
  let standard : Fin 4 → Poly R 4 := ![X 0^2,X 0*X 1,X 1^2,X 0*X 2+X 1*X 3]
  let D (i) := Q i-standard i
  let tests := Finset.univ.biUnion (fun i ↦ (D i).support.image (D i).coeff)
  refine ⟨tests,?_⟩
  intro k l _ _ _ _ α β same M N old new value
  have read {L : Type} [Field L] (φ : R →+* L) (i) : map φ (standard i)=rankTwoForms L i := by
    fin_cases i <;> simp [standard,rankTwoForms]
  funext i
  have van : map α (D i)=0 := by rw [show D i=_ from rfl,map_sub,old,read,value,sub_self]
  have lifted : map β (D i)=0 := by
    ext s
    rw [coeff_map]
    change β ((D i).coeff s)=0
    by_cases hs : s ∈ (D i).support
    · apply (same _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ hs⟩)).mp
      rw [←coeff_map,van]
      rfl
    · rw [notMem_support_iff.mp hs,map_zero]
  rw [show D i=_ from rfl,map_sub,new,read] at lifted
  exact sub_eq_zero.mp lifted

/-- A single avoided integer works in both prime windows. Its norm exponent
depends only on the number field and the original number of coordinates. -/
theorem rankTwo_reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T → F.IsHomogeneous 3 →
      (∀ i, integralWidth (F.coeff i : K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → (singularCodim g 3 ∧ rankTwoPresentation (geometric g)) →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (l : Type) [Field l]
        (ρ : 𝓞 K →+* l),ρ z≠0 → geoForm 3 (map ρ F) ∧ singularCodim (map ρ F) 3 ∧
          rankTwoPresentation (geometric (map ρ F)) := by
  obtain ⟨a,frame⟩ := normalPresentation_outputCertificate K n 4 4 _ rankTwo_outputTests
  obtain ⟨b,geometry⟩ := cubicGeometry_reductionCertificate K n
  refine ⟨a+b,?_⟩
  rintro F T big hom width g geo ⟨⟨d,dim,expected⟩,model⟩
  obtain ⟨G,hG,present⟩ := rankTwoPresentation_standard model
  obtain ⟨u,nu,hu,keep⟩ := frame F T big hom width geo (rankTwoNormal G hG) present
  obtain ⟨v,nv,hv,cone⟩ := geometry F T big hom.totalDegree_le (fun i _ ↦ width i)
  refine ⟨u*v,mul_ne_zero nu nv,?_,?_⟩
  · rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,pow_add]
    exact mul_le_mul hu hv (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  intro l _ ρ good
  rw [map_mul,mul_ne_zero_iff] at good
  obtain ⟨geo',_,N,pres,_,std⟩ := keep l ρ good.1
  have outputs : N.outputs=rankTwoForms (Alg l) := std rfl
  refine ⟨geo',⟨d,((cone l ρ good.2).2).trans dim,expected⟩,?_⟩
  obtain ⟨L,onto,eq⟩ := pres
  refine ⟨rankTwoNormal N.residual N.cubic,⟨L,onto,fun x ↦ ?_⟩,⟨rankTwoNormal_model _ _⟩⟩
  have same (y) : N.mapValue y=(rankTwoNormal N.residual N.cubic).mapValue y :=
    funext fun i ↦ congrArg (eval y) (congrFun outputs i)
  exact (eq x).trans (congrArg (fun v ↦ dot (L x).1 v+eval (L x).2 N.residual) (same (L x).2))

end DimensionGrowth.SingleLineOrdinaryRuling
