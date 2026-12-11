/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalCurveResidueLevel
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveModelFromMonodromy
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSourceAction
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiLisseCharacterRecognition
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LisseEtaleSheafMonodromy
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseSheafPullback
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.BoundaryInertiaInvariantsLevels
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CurveLevelPairingRepresentationExtension

/-! Independence of the chosen bounded site in the geometric generic fibre
dictionary for a finite arithmetic monodromy level. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.GroupCohomology
open scoped MatrixGroups
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

section Dictionary
variable {R : Type} [CommRing R] [Finite R] {U : Scheme.{0}} [ConnectedSpace U]
    (B B' : BigEtaleSite.{0}) (h : B.Contains U) (h' : B'.Contains U) (x : GeometricPoint U)
    (P : FiniteTypeContinuousModule.{0,1,1} R (EtaleFundamentalGroup U x))
local notation "Y" => B.obj U h
local notation "Y'" => B'.obj U h'
local notation "L" => lisseEtaleSheaf B (Y) x R
local notation "L'" => lisseEtaleSheaf B' (Y') x R
local notation "st" => (Scheme.pointSmallEtale x.hom).sheafFiber (A := ModuleCat.{1} R)
local instance arithmeticDictionaryConnected : ConnectedSpace (Y).obj := ‹ConnectedSpace U›
local instance arithmeticDictionaryConnected' : ConnectedSpace (Y').obj := ‹ConnectedSpace U›

/-- Two bounded presentations give isomorphic lisse sheaves of the same finite
representation whenever source automorphisms of the chosen point realize its monodromy. -/
def lisseLevel_changeSite (realizes : geometricPointRealizesMonodromy x) :
    (L).obj P ≅ (L').obj P := by
  let D := finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite B' (Y') x R
  let T := (L).obj P
  have loc := isFiniteTypeLocallyConstant_lisseEtaleSheaf B (Y) x P
  let Q := D.functor.obj ⟨T,loc⟩
  let j : T ≅ (L').obj Q := (ObjectProperty.ι _).mapIso (D.unitIso.app ⟨T,loc⟩)
  let c := ((st).mapIso j).toLinearEquiv
  let b := (lisseEtaleSheafModuleFiberIso B' (Y') x R (Iso.refl _) Q).toLinearEquiv
  let a := (lisseEtaleSheafModuleFiberIso B (Y) x R (Iso.refl _) P).toLinearEquiv
  let z := c.trans b
  let e := z.symm.trans a
  have comm (g : EtaleFundamentalGroup U x) (v : Q.obj.obj.obj.V) :
      e ((Q.obj.obj.obj.ρ g).asHom.hom v) = (P.obj.obj.obj.ρ g).asHom.hom (e v) := by
    obtain ⟨s,hs⟩ := realizes g
    obtain ⟨w,rfl⟩ := z.surjective v
    let m := (smallEtalePointHom U s).sheafFiber (A := ModuleCat.{1} R)
    have nat := ConcreteCategory.congr_hom (m.naturality j.hom) w
    have eq : etaleFundamentalGroupMulEquiv (Iso.refl (finiteEtaleFiberFunctor x)) g = g := by
      apply Aut.ext
      ext V v
      rfl
    have hQ := ConcreteCategory.congr_hom (sheafFiber_comp_lisseEtaleSheafModuleFiberIso_hom
      B' (Y') x R (Iso.refl _) s g hs Q) (c w)
    have hP := ConcreteCategory.congr_hom (sheafFiber_comp_lisseEtaleSheafModuleFiberIso_hom
      B (Y) x R (Iso.refl _) s g hs P) w
    rw [eq] at hQ hP
    have nat' : m.app ((L').obj Q) (c w) = c (m.app T w) := nat
    have q : z (m.app T w) = (Q.obj.obj.obj.ρ g).asHom.hom (z w) :=
      (congrArg b nat'.symm).trans hQ
    rw [← q]
    change a (z.symm (z _)) = (P.obj.obj.obj.ρ g).asHom.hom (a (z.symm (z w)))
    change a (m.app T w) = (P.obj.obj.obj.ρ g).asHom.hom (a w) at hP
    simpa only [LinearEquiv.symm_apply_apply] using hP
  exact j ≪≫ (L').mapIso (finiteTypeContinuousModuleIsoOfLinearEquiv R e comm)
end Dictionary

/-- At the geometric generic point of the coordinate open, every fundamental
group element acts by an actual automorphism of the source field. -/
theorem geometricGenericPoint_realizesLevelMonodromy (K : Type) [Field K] {U : Scheme.{0}}
    [IrreducibleSpace U] [ConnectedSpace U] (u : U ⟶ binaryProjectiveLine K) [IsOpenImmersion u] :
    geometricPointRealizesMonodromy (curveGeometricGenericPoint K u) := by
  intro g
  obtain ⟨a,rfl⟩ := curveGenericMonodromy_surjective K u g
  obtain ⟨t,ht⟩ := (AlgEquiv.restrictNormalHom_surjective (F := RatFunc K) (K₁ := GenericPoint K)
    (AlgebraicClosure (RatFunc K))) a
  change t.restrictNormal (GenericPoint K) = a at ht
  subst a
  rw [curveGenericMonodromy_sourceAction]
  let α := Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (AlgEquiv.toRingEquiv t)).op
  let fixed := sourceAut_fixesCurveGenericPoint K u t
  let s : GeometricPoint.Hom (curveGeometricGenericPoint K u) (curveGeometricGenericPoint K u) := ⟨α.hom,fixed⟩
  exact ⟨s,Stacks.EtaleCohomology.GeometricPoint.sourceAutElement_hom_eq_finiteEtaleFiberMap (curveGeometricGenericPoint K u) α fixed s rfl⟩

section Generic
variable {K S W : Type} [Field K] [Field S] [Finite S] [CharP S 2]
    [AddCommGroup W] [Module S W] {U : Scheme.{0}} [IrreducibleSpace U] [ConnectedSpace U]
    (B : BigEtaleSite.{0}) (hU : B.Contains U) (u : U ⟶ binaryProjectiveLine K) [IsOpenImmersion u]
    {τ : Representation S (GeometricGroup K) W} (A : GenericCurveLocalSystem K u τ)
local notation "x" => curveGeometricGenericPoint K u
local notation "B₀" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "h₀" => BigEtaleSite.contains_ofSet ({U} : Set Scheme.{0}) (Set.mem_singleton U)
local notation "U₀" => (B₀).obj U (h₀)
local instance arithmeticLevelOpenConnected : ConnectedSpace ((B).obj U hU).obj := ‹ConnectedSpace U›
local instance arithmeticLevelGenericConnected : ConnectedSpace (U₀).obj := ‹ConnectedSpace U›

/-- Identify the given small local system with the monodromy sheaf in the
arithmetic bounded site via its action on the original coordinate function field. -/
def GenericCurveLocalSystem.liftedLevelIso
    (P : FiniteTypeContinuousModule.{0,1,1} S (EtaleFundamentalGroup U (x)))
    (e : W ≃ₗ[S] P.obj.obj.obj.V)
    (comm : ∀ g v, e (τ g v) = (P.obj.obj.obj.ρ ((curveGenericMonodromy K u) g)).asHom.hom (e v)) :
    liftedResidualSystem A.F ≅ (lisseEtaleSheaf B (B.obj U hU) (x) S).obj P := by
  let D := finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite (B₀) (U₀) (x) S
  let M := D.functor.obj ⟨liftedResidualSystem A.F,A.lisse⟩
  let a := A.linearFibre.symm.trans e
  have hq (g : EtaleFundamentalGroup U (x)) (z : M.obj.obj.obj.V) :
      a ((M.obj.obj.obj.ρ g).asHom.hom z) = (P.obj.obj.obj.ρ g).asHom.hom (a z) := by
    obtain ⟨g,rfl⟩ := curveGenericMonodromy_surjective K u g
    obtain ⟨v,rfl⟩ := A.linearFibre.surjective z
    change e (A.linearFibre.symm _) = (P.obj.obj.obj.ρ _).asHom.hom (e (A.linearFibre.symm (A.linearFibre v)))
    rw [← A.linearEquivariant, A.linearFibre.symm_apply_apply,A.linearFibre.symm_apply_apply,comm]
  let t : liftedResidualSystem A.F ≅ (lisseEtaleSheaf (B₀) (U₀) (x) S).obj M :=
    (ObjectProperty.ι _).mapIso (D.unitIso.app ⟨liftedResidualSystem A.F,A.lisse⟩)
  exact t ≪≫ (lisseEtaleSheaf (B₀) (U₀) (x) S).mapIso (finiteTypeContinuousModuleIsoOfLinearEquiv S a hq) ≪≫
    lisseLevel_changeSite (B₀) B (h₀) hU (x) P (geometricGenericPoint_realizesLevelMonodromy K u)
end Generic

section Arithmetic
variable {K : Type} [Field K] (B : BigEtaleSite.{0}) {X Y : B.Scheme}
    [ConnectedSpace X.obj] [IsNoetherian X.obj] [ConnectedSpace Y.obj] [IrreducibleSpace Y.obj]
    (g : Y ⟶ X) (u : Y.obj ⟶ binaryProjectiveLine K) [IsOpenImmersion u]
    [∀ (n : ℕ) (S T : B.Scheme) (a : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B a).sheafPushforwardContinuous
        (ModuleCat.{1} (ZMod (2^(n+1)))) (SmallEtale.topology B S.obj S.property)
        (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
local notation "x" => curveGeometricGenericPoint K u
variable {r : ℕ} (ρ : EtaleFundamentalGroup X.obj ((curveGeometricGenericPoint K u).map g.hom) →* GL (Fin r) ℤ_[2])
    (hρ : Continuous ρ)
local notation "F" => representationLAdicSheaf B X ((x).map g.hom)
  (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X ((x).map g.hom)) ρ hρ

/-- The arithmetic tower's first layer pulls back to the original small system
classified by the restricted residual action on the coordinate curve. -/
def arithmeticFirstLevel_pullbackIso
    (A : GenericCurveLocalSystem (S := ZMod 2) (W := Fin r → ZMod 2) K u
      ((levelRepresentation ρ 1).comp (curveModelGenericRestriction K u g.hom).toMonoidHom)) :
    liftedResidualSystem A.F ≅ (etaleModuleInverseImage.{0,0} (ZMod 2) g.hom).obj
      (LAdicSheaf.etaleLevel B X 2 (F) 0) := by
  let Q := levelModule.{1,1} ρ hρ 1
  let P := (finiteTypeContinuousModuleRes (ZMod 2) (etaleFundamentalGroupMap g.hom (x))).obj Q
  let t := A.liftedLevelIso B Y.property u P (levelULiftEquiv.{1} (ℓ := 2) (r := r) 1).symm (by
    intro h v
    rfl)
  let m := (nonempty_etaleModuleInverseImage_lisseEtaleSheaf_iso B g (x) (ZMod 2) Q).some
  exact t ≪≫ m.symm ≪≫ (etaleModuleInverseImage.{0,0} (ZMod 2) g.hom).mapIso
    (representationLevelEtaleIso B X ((x).map g.hom) ρ hρ 0).symm
end Arithmetic
end DimensionGrowth.Fourier
