/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricOriginalSquare
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpans
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpaceNormalModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryAllHeights
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularLinearSpaceSpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular

/-! The four normal variables of a maximal linear singular component
and its effective quotient over the original field. The component and
the normal system can be defined only over the geometric closure. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
variable {K : Type} [Field K] [CharZero K] {n f : ℕ} {F : Poly K n}

/-- Recover an independent quaternary system directly from the two
geometric hypotheses of `Claim.maximalLinearComponent`. The number of outputs is exact. -/
theorem maximalLinear_normalModel (geo : geoForm 3 F) (cod : singularCodim F 3) (span : spanCase F 4) :
    ∃ f, ∃ M : NormalForms (Alg K) 4 f, M.hasModel (geometric F) ∧ effective F=f+4 := by
  obtain ⟨Z,comp,width⟩ := span
  let S := Submodule.span (Alg K) Z
  have linear : Z = (S : Set _) := by
    apply algebraicSet_eq_span_of_dim comp.1.1
    obtain ⟨d,dim,amb⟩ := cod
    rw [comp.2.2.2,dim,show finrank (Alg K) (Submodule.span (Alg K) Z) = d by omega]
  have inside : (S : Set _)⊆singularCone (geometric F) := linear ▸ comp.2.2.1
  obtain ⟨f,M,model,_⟩ := singularSpace_normalModel (geo.1.map _) S width inside
  exact ⟨f,M,model,BinaryOutputCoordinates.quaternaryNormal_effective_of_singularCodim cod M model⟩

omit [CharZero K] in
/-- At singular codimension three, the coefficient space of any
quaternary presentation is itself a geometric maximal component. -/
theorem quaternaryNormal_spanCase (large : 5≤n) (cod : singularCodim F 3)
    (M : NormalForms (Alg K) 4 f) (model : M.hasModel (geometric F)) : spanCase F 4 := by
  obtain ⟨L,onto,values⟩ := model
  let T := (LinearMap.snd (Alg K) (Vec (Alg K) f) (Vec (Alg K) 4)).comp L
  have sur : Function.Surjective T := Prod.snd_surjective.comp onto
  have ranks := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top] at ranks
  simp only [finrank_fin_fun] at ranks
  change 4+finrank (Alg K) T.ker=n at ranks
  exact spanCase_four_of_singularSpace large cod ⟨T.ker,by omega,
    fun x hx ↦ M.singular_of_normalZero L values x hx⟩

/-- The effective cubic and its surjective projection are over the
ground field. The same geometric normal system descends through this
projection, even when its maximal component has Galois conjugates. -/
theorem quaternaryNormal_groundQuotient (geo : geoForm 3 F) (cod : singularCodim F 3)
    (M : NormalForms (Alg K) 4 f) (model : M.hasModel (geometric F)) :
    ∃ G : Poly K (f+4), geoForm 3 G ∧ effective G=f+4 ∧ singularCodim G 3 ∧
      M.hasModel (geometric G) ∧ presents F (fun x ↦ eval x G) := by
  have rank := BinaryOutputCoordinates.quaternaryNormal_effective_of_singularCodim cod M model
  obtain ⟨G,⟨full,N,pres,eq⟩,L,onto,values⟩ :=
    (geomNormal_effectivePresentation (fun Q ↦ Q=M) F).mp ⟨rank,M,model,rfl⟩
  exact ⟨G,surjectiveQuotient_geoForm L onto geo values,full,
    ((surjectiveQuotient_singularGeometry L onto geo values).1 3).mp cod,eq ▸ pres,L,onto,values⟩

end DimensionGrowth
