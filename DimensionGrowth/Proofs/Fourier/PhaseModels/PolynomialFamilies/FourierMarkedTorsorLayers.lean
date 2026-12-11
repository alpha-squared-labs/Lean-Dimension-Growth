/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedCurveBinaryIntegral
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinaryTorsorLayers
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocallyConstantPullback.InverseImageFiniteTypeLocallyConstant

/-! The marked compactification test on the canonical Artin–Schreier
torsor of the parameter line. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ConstantSheaf Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A proper model of the specified map, with regular Cartier marking and
the étale polynomial coordinates of Stacks 0EYH. -/
@[expose] def HasProperMarkedCurveModel {R : Type} [CommRing R] {V : Scheme.{0}} (f : V ⟶ Spec (.of R)) : Prop :=
  ∃ (X : Scheme.{0}) (_ : IsNoetherian X) (p : X ⟶ Spec (.of R)) (_ : IsProper p)
    (D : X.IdealSheafData), normalizationMarkedLineCoordinates p D ∧
      Stacks.Divisors.IsEffectiveCartierDivisor D ∧
      (∀ z : D.subscheme, IsRegularLocalRing (D.subscheme.presheaf.stalk z)) ∧
      ∃ e : V ≅ Scheme.Opens.toScheme (X:=X) (D.support.compl : X.Opens),
        e.hom ≫ Scheme.Opens.ι (X:=X) (D.support.compl : X.Opens) ≫ p = f

/-- A model provides compactifications of the original source map. -/
theorem HasProperMarkedCurveModel.compactification {R : Type} [CommRing R] {V : Scheme.{0}}
    {f : V ⟶ Spec (.of R)} (model : HasProperMarkedCurveModel f) : Nonempty (CompactificationOf (Over.mk f)) := by
  obtain ⟨X,_,p,_,D,_,_,_,e,rfl⟩ := model
  let W : X.Opens := D.support.compl
  have J := (CompactificationOf.ofProper p).restrictOpen (e.hom ≫ W.ι)
  exact ⟨by simpa only [Category.assoc] using J⟩

/-- Changing the specified source by an isomorphism transports the same
marked model without changing the base or the marking. -/
theorem HasProperMarkedCurveModel.precompIso {R : Type} [CommRing R] {V U : Scheme.{0}}
    {f : V ⟶ Spec (.of R)} (model : HasProperMarkedCurveModel f) (v : U ≅ V) :
    HasProperMarkedCurveModel (v.hom ≫ f) := by
  obtain ⟨X,noeth,p,proper,D,coords,cart,reg,e,rfl⟩ := model
  exact ⟨X,noeth,p,proper,D,coords,cart,reg,v ≪≫ e,Category.assoc ..⟩

section Torsor
variable (k : Type) [Field k] [Fintype k] {R A : Type} [CommRing R] [IsNoetherianRing R]
  [_root_.IsReduced R] [Algebra k R] [CommRing A] (r : A)
  {U W : Scheme.{0}} (h : U ⟶ Spec (.of A)) (g : W ⟶ Spec (.of A))
  (j : CompactificationOf (Over.mk g)) (f : U ⟶ Spec (.of R)) (M : EtaleModules.{0,0} (ZMod 2) W)
local notation "v" => pullback.snd (Stacks.ArtinSchreier.coverHom k A r) h
local notation "Fq" q:arg => (etaleModuleInverseImage.{0,0} (ZMod 2) h).obj (PhasePair.relativeCompactCohomology (ZMod 2) g j M q)

/-- For the actual canonical torsor, a single marked model computes every
unweighted compact layer. The local-system and stalk inputs are taken below
the torsor, on the punctured phase line. -/
theorem binaryTorsorLayers_of_markedCurveModel (odd : ringChar k ≠ 2)
    [ConnectedSpace (show Scheme.{0} from pullback (Stacks.ArtinSchreier.coverHom k A r) h)]
    (model : HasProperMarkedCurveModel ((v) ≫ f)) (x : GeometricPoint (pullback (Stacks.ArtinSchreier.coverHom k A r) h))
    (lc : ∀ q : ℤ, IsFiniteTypeLocallyConstant (ZMod 2) U.smallEtaleTopology (Fq q))
    (bound : ∀ q : ℤ, Nat.card (binaryCompactStalk (x.map (v)) (Fq q)) < ringChar k) :
    UntwistedOpenTorsorLayers k (ZMod 2) r h g j f M := by
  obtain ⟨J⟩ := model.compactification
  obtain ⟨X,_,p,_,D,coords,cart,reg,e,eq⟩ := model
  refine ⟨J,fun q i ↦ ?_⟩
  let G := (etaleModuleInverseImage.{0,0} (ZMod 2) (v)).obj (Fq q)
  have lisse : IsFiniteTypeLocallyConstant (ZMod 2) _ G := isFiniteTypeLocallyConstant_sheafPullback
    U.smallEtaleTopology _ (ZMod 2) (smallEtaleBaseChange (v)) (CoverPreserving.of_isContinuous _ _ _) _ (lc q)
  let st := ((etaleModuleStalkPullbackIso (ZMod 2) (v) x.hom).app (Fq q)).toLinearEquiv.toEquiv
  exact markedCurveBinaryIntegral_lisse_of_sourceIso k odd p D coords cart reg e ((v) ≫ f) eq x G lisse
    ((Nat.card_congr st).trans_lt (bound q)) J i
end Torsor
end DimensionGrowth.Fourier
