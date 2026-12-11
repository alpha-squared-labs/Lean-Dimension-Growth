/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.QuinticOriginalEffective
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientConicScrollDeterminant
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.AmbientIntegralSections
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.AmbientMarkedSectionOpen
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientSpanRecognition

/-! The effective dimension conclusion of the classification for a spanning singular component and its full
nine-variable determinant model. Only eight effective coordinates and
a quintic singular component can still require higher-degree MIN. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

/-- A component of degree at least six provides five marks and the
two ambient cubic scrolls, independently of higher-degree MIN. -/
theorem spanningSingular_determinant_of_six {F : Poly k n} {S : Set (Vec k n)} {δ : ℕ}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (full : effective F=n) (high : 8≤n)
    (component : maxSingularComponent F S) (span : Submodule.span k S=⊤) (dim : affineDim S=↑(n-4))
    (degree : coneDegree S (n-5) δ) (six : 6≤δ) : ∃ L : Vec k n →ₗ[k] Mat k 3,∀ x,eval x F=(L x).det := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  have dimension : affineDim S=↑(m-3) := by simpa only [show m+1-4=m-3 by omega] using dim
  obtain ⟨p,point,np,_,smooth⟩ := spanningSet_regularCentre component.2.1 span dimension
    (A:=1) (fun h ↦ component.2.1.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  obtain ⟨P⟩ := spanningCubicProjection_exists hom irr full (by omega) component span dimension point np
  obtain ⟨b,image,lower⟩ := P.imageDegree_lower (by omega) point smooth
    ((show m+1-5=m-4 by omega) ▸ degree)
  have size : 4+((m-5)+1)=m := by omega
  let e : Fin 4 ⊕ Fin ((m-5)+1) ≃ Fin m := finSumFinEquiv.trans (finCongr size)
  have graphDegree : coneDegree P.imageClosure ((m-5)+1) b := (show m-4=(m-5)+1 by omega) ▸ image
  obtain ⟨I,hI,J,hJ,neq,incI,incJ⟩ := P.twoComponents_of_denseIntegralSections dimension e graphDegree
    (by omega) (P.componentIntegral_inOpen e)
  exact P.twoCubicComponentDeterminant (by omega) I J hI hJ neq incI incJ

/-- In at least nine effective variables, every such spanning component
gives an actual determinant in the vertex-free coordinates. -/
theorem spanningSingular_nine_determinant {F : Poly k n} {S : Set (Vec k n)}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (full : effective F=n) (high : 9≤n)
    (component : maxSingularComponent F S) (span : Submodule.span k S=⊤) (dim : affineDim S=↑(n-4)) :
    ∃ L : Vec k n →ₗ[k] Mat k 3,∀ x,eval x F=(L x).det := by
  obtain ⟨δ,degree,_⟩ := spanningCone_exists_degree_ge_codimension component.1 component.2.1 span
    (d:=n-5) (c:=4) (by simpa only [show n-5+1=n-4 by omega] using dim) (by omega)
  exact spanningSingular_determinant_of_six hom irr full (by omega) component span dim degree
    (spanningSingular_degree_ge_six_high hom irr full high component span degree)

/-- The vertex-free base has projective dimension at most seven. At
dimension seven the original coordinates already carry a high determinant
model, independently of the general minimal-degree classification. -/
theorem ambientSpan_nine_geometry {K : Type} [Field K] [CharZero K] {F : Poly K n}
    (geo : geoForm 3 F) (cod : singularCodim F 3) (span : spanCase F 0) :
    effective F≤9 ∧ (9≤effective F → detHigh (geometric F)) := by
  by_cases high : 9≤effective F
  · have geom := ambientSpan_geometry_of_baseDeterminant geo cod span
      (fun _ _ hom irr full _ comp spans dim _ ↦ spanningSingular_nine_determinant hom irr full high comp spans dim)
    exact ⟨geom.1,fun _ ↦ geom.2 (by omega)⟩
  · exact ⟨by omega,fun g ↦ (high g).elim⟩

/-- In exactly nine effective coordinates the presenting matrix is
surjective onto the whole matrix space, also in the original coordinates. -/
theorem ambientSpan_nine_fullDeterminant {K : Type} [Field K] [CharZero K] {F : Poly K n}
    (geo : geoForm 3 F) (cod : singularCodim F 3) (span : spanCase F 0) (high : 9≤effective F) :
    determinantModel (geometric F) := by
  have fromSection {r : ℕ} (sectionModel : determinantSection (geometric F) r) : determinantModel (geometric F) := by
    obtain ⟨_,L,_,_,formula⟩ := sectionModel
    have rank : effective (geometric F)≤finrank (Alg K) L.range := linearDeterminant_effective (geo.1.map _) L formula
    have degree : effective (geometric F)=effective F := effective_baseChange (E:=Alg K) F
    have nine : finrank (Alg K) (Mat (Alg K) 3)=9 := by rw [Module.finrank_matrix]; simp
    have full : L.range=⊤ := Submodule.eq_top_of_finrank_eq
      ((Submodule.finrank_le L.range).antisymm (nine.le.trans ((high.trans_eq degree.symm).trans rank)))
    exact ⟨L,LinearMap.range_eq_top.mp full,formula⟩
  rcases (ambientSpan_nine_geometry geo cod span).2 high with h | h | h
  · exact h
  · exact fromSection h
  · exact fromSection h

/-- The determinant and hyperplane section counts supply the sharp original-height estimate in the
entire nine-effective-variable branch, for any number of vertex variables. -/
theorem ambientSpan_nine_sharp (determinants : Claim.determinantAndSections)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ singularCodim F 3 ∧ spanCase F 0 ∧ 9≤effective F) := by
  obtain ⟨c,hc,h⟩ := determinants K n
  exact ⟨c,hc,fun F geo B hB ⟨cod,span,high⟩ ↦ h F geo B hB ((ambientSpan_nine_geometry geo cod span).2 high)⟩

end DimensionGrowth
