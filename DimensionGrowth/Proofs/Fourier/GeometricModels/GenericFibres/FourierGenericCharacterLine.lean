/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualStalkNaturality
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricStalkPullback
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedCharacterEuler
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSmallLisseLevels
import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleFrobenius
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant

/-! The generic representation of an actual pullback Artin–Schreier line. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierInfinity
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

variable {k S K R : Type} [Field k] [Fintype k] [Field K] [Algebra k K] [CommRing R] [Algebra k R]
    [Field S] [Finite S] [CharP S 2] {U : Scheme.{0}} [IrreducibleSpace U]
    (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
local notation "F₀" => RatFunc K
local notation "Ω₀" => AlgebraicClosure (RatFunc K)
local notation "E₀" => GenericPoint K
local notation "x₀" => curveGeometricGenericPoint K j
local notation "src" τ:arg => Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (AlgEquiv.toRingEquiv τ)).op
local notation "ptAct" τ:arg => smallEtalePointHom U
  (⟨(src τ).hom,sourceAut_fixesCurveGenericPoint K j τ⟩ : GeometricPoint.Hom (x₀) (x₀))
local notation "M₀" => ModuleCat.{0} S

variable (ψ : AddChar k S)

omit [Field k] [Algebra k K] in
private theorem mapped_root {v : RatFunc K} {z : GenericPoint K}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) v) :
    (algebraMap (E₀) (Ω₀) z) ^ Fintype.card k - algebraMap (E₀) (Ω₀) z = algebraMap (F₀) (Ω₀) v := by
  let ι := algebraMap (GenericPoint K) (AlgebraicClosure (RatFunc K))
  calc
    _ = ι (z ^ Fintype.card k - z) := by rw [ι.map_sub,ι.map_pow]
    _ = ι (algebraMap (RatFunc K) (GenericPoint K) v) := congrArg ι root
    _ = _ := (IsScalarTower.algebraMap_apply (RatFunc K) (GenericPoint K) (AlgebraicClosure (RatFunc K)) v).symm

omit [Finite S] [CharP S 2] in
private theorem character_restrict {v : RatFunc K} {z : GenericPoint K}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) v) (τ : Gal((Ω₀)/(F₀))) :
    character ψ root (τ.restrictNormal (E₀)) = character ψ (mapped_root root) τ := by
  have ht : translation root (τ.restrictNormal (E₀)) = translation (mapped_root root) τ := by
    apply Multiplicative.toAdd.injective
    apply (algebraMap k (Ω₀)).injective
    have inc (a : k) : algebraMap k (Ω₀) a = algebraMap (E₀) (Ω₀) (algebraMap k (E₀) a) := by
      rw [IsScalarTower.algebraMap_apply k (F₀) (E₀),← IsScalarTower.algebraMap_apply (F₀) (E₀) (Ω₀),
        ← IsScalarTower.algebraMap_apply k (F₀) (Ω₀)]
    rw [inc ((translation root _).toAdd),translation_spec,translation_spec,
      (algebraMap (E₀) (Ω₀)).map_sub,τ.restrictNormal_commutes]
  change (ψ.toMonoidHom.toHomUnits (translation root _))⁻¹ =
    (ψ.toMonoidHom.toHomUnits (translation (mapped_root root) _))⁻¹
  rw [ht]

/-- A regular phase on the curve computing the given generic rational function
gives a small local system realizing its original absolute Galois character. -/
def genericCharacterLine {v : RatFunc K} {z : GenericPoint K}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) v) [Nontrivial R] (r : R) (et : Algebra.Etale R (Cover k r))
    (f : R →+* F₀) (onConstants : ∀ a : k, f (algebraMap k R a) = algebraMap k (F₀) a)
    (u : U ⟶ Spec (.of R)) (proj : (x₀).hom ≫ u = Spec.map (CommRingCat.ofHom ((algebraMap (F₀) (Ω₀)).comp f)))
    (value : f r = v) :
    {L : GenericCurveLocalSystem K j (characterLine (character ψ root)) //
      L.F = (arithmeticPullback u (M₀)).obj (characterSheaf r et ψ)} := by
  subst v
  let L := characterSheaf r et ψ
  let G := (arithmeticPullback u (M₀)).obj L
  have l : ftlcProperty U S (liftedResidualSystem G) :=
    Deligne.liftedModule_finiteTypeLocallyConstant U S G
      (arithmeticPullback_locallyConstant (M₀) u L (characterSheaf_isLocallyConstant r et ψ))
  let p := Spec.map (CommRingCat.ofHom ((algebraMap (F₀) (Ω₀)).comp f))
  let b := (arithmeticPointStalkIso (A := M₀) (x₀).hom u p proj).app L
  let t : Fibre k (((algebraMap (F₀) (Ω₀)).comp f) r) := ⟨_,mapped_root root⟩
  let e := characterStalkEvaluation r et ψ ((algebraMap (F₀) (Ω₀)).comp f) (geometricBase_compatible f onConstants) t
  let basis := e.symm.trans b.symm.toLinearEquiv
  let rho := characterLine (character ψ root)
  have action (τ : Gal((Ω₀)/(F₀))) (c : S) :
      basis (rho (τ.restrictNormal (E₀)) c) = (ptAct τ).sheafFiber.app G (basis c) := by
    let g := AffineEtaleStalk.pointMap f τ
    have h := arithmeticPointStalkIso_sourceAction (S := S) (x₀).hom u p proj (src τ).hom
      (ptAct τ) g (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) L
    have co : (ptAct τ).sheafFiber.app G (b.inv (e.symm c)) = b.inv (g.sheafFiber.app L (e.symm c)) :=
      ConcreteCategory.congr_hom h (e.symm c)
    change basis ((character ψ root (τ.restrictNormal (E₀)) : S) • c) = _
    have scalar : g.sheafFiber.app L (e.symm c) = (character ψ t.property τ : S) • e.symm c :=
      characterSheaf_galois_smul r et ψ f onConstants t τ _
    exact (basis.map_smul _ c).trans ((congrArg (fun a : Sˣ ↦ (a : S) • basis c)
      (character_restrict ψ root τ)).trans ((b.inv.hom.map_smul _ (e.symm c)).symm.trans
        ((congrArg (fun y ↦ b.inv y) scalar.symm).trans co.symm)))
  exact ⟨genericCurveLineOfStalk K j G l rho basis action, genericCurveLineOfStalk_sheaf K j G l rho basis action⟩

end DimensionGrowth.Fourier
