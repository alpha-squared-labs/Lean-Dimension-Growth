/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveGenericPoint
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FiniteFieldFrobeniusElement
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FundamentalGroupLocallyConstant.FibreStalk
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.SourceAutGaloisElement

/-! The action at the original generic geometric point of a punctured
projective line, in terms of precomposition on its finite étale fibres. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K : Type) [Field K] {U : Scheme.{0}} [IrreducibleSpace U]
    (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
local notation "F" => RatFunc K
local notation "Ω" => AlgebraicClosure (F)
local notation "algPt" => algebraicClosureGeometricPoint (F) (Ω)
local notation "η" => puncturedLineGenericPoint K j
local notation "x₀" => curveGeometricGenericPoint K j
local notation "src" τ:arg => Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (AlgEquiv.toRingEquiv τ)).op

private theorem overField (τ : Gal((Ω)/(F))) : (src τ).hom ≫ (algPt).hom = (algPt).hom := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 2
  ext a
  exact τ.commutes a

/-- Every automorphism over the coordinate field fixes the geometric point of the open. -/
theorem sourceAut_fixesCurveGenericPoint (τ : Gal((Ω)/(F))) :
    (src τ).hom ≫ (x₀).hom = (x₀).hom := by
  change (src τ).hom ≫ (algPt).hom ≫ (η) = (algPt).hom ≫ (η)
  rw [← Category.assoc,overField]

/-- Under the canonical surjection to the geometric fundamental group of the open,
the restriction of an automorphism of the algebraic closure acts by precomposition. -/
theorem curveGenericMonodromy_sourceAction (τ : Gal((Ω)/(F))) :
    curveGenericMonodromy K j (τ.restrictNormal (GenericPoint K)) = (x₀).sourceAutElement (src τ)
      (sourceAut_fixesCurveGenericPoint K j τ) := by
  change etaleFundamentalGroupMap (η) (algPt)
    (galoisEquivEtaleFundamentalGroup (F) (GenericPoint K) (Ω) (τ.restrictNormal (GenericPoint K))) = _
  rw [galoisEquivEtaleFundamentalGroup_eq_sourceAutElement (F) (GenericPoint K) (Ω)
    (τ.restrictNormal (GenericPoint K)) τ (fun a ↦ (AlgEquiv.restrictNormal_commutes τ (GenericPoint K) a).symm)
    (overField K τ)]
  exact etaleFundamentalGroupMap_sourceAutElement (η) (algPt) (src τ) (overField K τ)

/-- On a finite locally constant sheaf of sets the stalk map of an automorphism
of the source is precisely its action on the representing finite étale cover. -/
theorem finiteLocallyConstantStalk_sourceAction (B : BigEtaleSite.{0}) (X : B.Scheme) [ConnectedSpace X.obj]
    (s : GeometricPoint X.obj) (α : s.source ≅ s.source) (hα : α.hom ≫ s.hom = s.hom)
    (G : FiniteLocallyConstantSheaf B X) :
    (geometricPointStalkMap B X.obj X.property (⟨α.hom,hα⟩ : GeometricPoint.Hom s s)
        (Type 1)).app G.obj.obj ≫ (finiteLocallyConstantStalkIso B X s).hom.app G =
      (finiteLocallyConstantStalkIso B X s).hom.app G ≫
        uliftFunctor.{1}.map (((s.sourceAutElement α hα).asIso.app
          ((finiteLocallyConstantFiniteEtaleEquivalence B X).functor.obj G)).hom) := by
  exact geometricPointStalkMap_finiteLocallyConstantStalkIso B X (⟨α.hom,hα⟩ : GeometricPoint.Hom s s) G

end DimensionGrowth.Fourier
