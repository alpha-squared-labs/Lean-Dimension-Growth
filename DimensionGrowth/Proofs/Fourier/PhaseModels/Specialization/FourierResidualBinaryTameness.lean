/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualBinaryMonodromy
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformReducedPhaseBoundary
import Mathlib.Data.Nat.Prime.Factorial
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveGenericPoint
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FundamentalGroupLocallyConstant.FibreStalk
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.ZModGeometricFibre
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GeometricPointFiberUnconditional
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleCofinality

/-! Tameness of the represented binary sheaf on the residual phase line.
The action is the geometric monodromy on its finite étale fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier Stacks.FundamentalGroup
open scoped WithZero
attribute [local instance 2000] IrreducibleSpace.connectedSpace
set_option Elab.async false
set_option maxHeartbeats 600000
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {U : Scheme.{0}} [ConnectedSpace U]
local notation "site" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "base" => (site).obj U (BigEtaleSite.contains_ofSet _ (Set.mem_singleton U))
variable (H : EtaleModules.{0,0} (ZMod 2) U) (loc : zmodFiniteTypeLocallyConstant 2 U H)
local notation "G" => zmodFibreSetSheaf 2 (site) (base) ⟨H,loc⟩

/-- The finite étale cover representing the projected binary sheaf on
its lisse open, in the same coefficient universe as compact direct image. -/
def residualBinaryCover : FiniteEtaleOver U := (representingCover (site) (base)).obj (G)

@[no_expose] def residualBinaryCoverStalk (x : GeometricPoint U) :
    binaryCompactStalk x H ≃ (finiteEtaleFiberFunctor x).obj (residualBinaryCover H loc) := by
  letI : PreservesFilteredColimitsOfSize.{0,0} (forget (ModuleCat.{1} (ZMod 2))) :=
    ⟨fun J _ _ ↦ by
      have : PreservesFilteredColimitsOfSize.{0,0} (forget AddCommGrpCat.{1}) :=
        preservesFilteredColimitsOfSize_shrink.{0,1,0,1} _
      exact comp_preservesColimitsOfShape (forget₂ (ModuleCat.{1} (ZMod 2)) AddCommGrpCat.{1}) (forget AddCommGrpCat.{1})⟩
  let Φ := Scheme.pointSmallEtale x.hom
  let forgetMod := forget (ModuleCat.{1} (ZMod 2))
  let e := (Φ.presheafFiberCompIso (forget (ModuleCat.{1} (ZMod 2)))).app H.obj
  let charts := neighborhoodInclusionPublic (site) U (base).property x
  let baseChange := Functor.Final.colimitIso charts.op ((Functor.Elements.π Φ.fiber).op ⋙ H.obj ⋙ forgetMod)
  let c := (finiteLocallyConstantStalkIso (site) (base) x).app (G)
  exact e.toEquiv.symm.trans (baseChange.toEquiv.symm.trans (c.toEquiv.trans Equiv.ulift))

abbrev residualBinaryPointAction (x : GeometricPoint U) :=
  MulAction.toPermHom (EtaleFundamentalGroup U x) ((finiteEtaleFiberFunctor x).obj (residualBinaryCover H loc))

variable [IrreducibleSpace U] (K : Type) [Field K] (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
local notation "η" => curveGeometricGenericPoint K j
local notation "F" => RatFunc K
local notation "Ω" => GenericPoint K
local notation "Y" => residualBinaryCover H loc
local notation "V" => (finiteEtaleFiberFunctor (η)).obj (Y)

/-- The canonical permutation action at the geometric generic point. -/
def residualBinaryCurveAction : GeometricGroup K →* Equiv.Perm (V) :=
  (residualBinaryPointAction H loc (η)).comp (curveGenericMonodromy K j).toMonoidHom

/-- Tameness of the actual finite étale fibre of the sheaf at every
prolongation of every geometric discrete place, including infinity. -/
theorem residualBinaryCurve_upperKernel {p : ℕ} [Fact p.Prime] [CharP K p]
    (large : Nat.card (binaryCompactStalk (η) H) < p)
    (v : Valuation (F) ℤᵐ⁰) (nv : Function.Surjective v) (O : ValuationSubring (Ω))
    (above : O.comap (algebraMap (F) (Ω)) = v.valuationSubring) {t : ℝ} (pos : 0 < t) :
    upperAt (F) O t ≤ (residualBinaryCurveAction H loc K j).ker := by
  have : CharP (F) p := charP_of_injective_algebraMap (algebraMap K (F)).injective p
  have : Finite (V) := finite_finiteEtaleFiber (η) (Y)
  apply binaryStalk_upperKernel ((Nat.card_congr (residualBinaryCoverStalk H loc (η))).symm.trans_lt large) v nv O above _ _ pos
  intro x
  let : TopologicalSpace (V) := ⊥
  have : DiscreteTopology (V) := ⟨rfl⟩
  have open₀ : IsOpen {g : EtaleFundamentalGroup U (η) | g • x = x} :=
    @Continuous.isOpen_preimage _ _ (functorAutomorphismTopology _) ⊥ _
      (continuous_componentEmbedding_apply (finiteEtaleFiberFunctor (η)) (Y) x) {x} trivial
  exact open₀.preimage (curveGenericMonodromy K j).continuous

section Projection
open MvPolynomial
variable {k : Type} [Field k] [Fintype k] {b : ℕ} (p n : ℕ) (s : IntegralPatternFormat b)
  (a : Finset (Fin s.1.val))
local notation "j₀" => integralSignedGraphWeightIndex p n
local notation "h₀" => integralSignedGraphPhaseIndices p n
local notation "T₀" => integralSignedCellRing s (p+n+2) a (j₀)
local notation "u₀" => integralSignedCellCoordinate s (p+n+2) a (j₀) (j₀)
local notation "et₀" => (integralSignedCell_quadraticCover s (p+n+2) a (j₀)).1
local notation "J₀" => integralProjectedCellCompactification p n s a (h₀)
local notation "π₀" => integralSignedCellProjection s a (j₀) (h₀)
local notation "sp" t:arg => Spec.map (CommRingCat.ofHom t)
local notation "K₀" => Alg k

/-- On a geometric phase curve testing the original projection cut,
all positive upper groups at every boundary place act trivially on
each sheaf before the Artin–Schreier twist. -/
def integralPhaseProjectionTameOn (θ : IntegralPatternRing (p+n+2) b s →+* (K₀))
    (P : PrimeSpectrum (Poly (K₀) (p+1))) (d : Poly (K₀) (p+1)) : Prop :=
  ∀ (W : Scheme.{0}) [IsReduced W] [IrreducibleSpace W] (j : W ⟶ binaryProjectiveLine (K₀))
    [IsOpenImmersion j] (c : W ⟶ Spec (.of (Poly (K₀) (p+1)))),
    (∀ z : W, P.asIdeal ≤ (c z).asIdeal ∧ d ∉ (c z).asIdeal) →
    ∀ (Z : Scheme.{0}) (t : Z ⟶ Spec (.of (T₀))) (f : Z ⟶ W)
      (sq : IsPullback t f (π₀) (c ≫ sp (MvPolynomial.map (σ:=Fin (p+1)) θ))) (i : ℤ),
      let A := PhasePair.relativeCompactCohomology (ZMod 2) f ((J₀).baseChange sq)
        ((etaleModuleInverseImage.{0,0} (ZMod 2) t).obj (finiteKummerCoefficient (u₀) (et₀) (ZMod 2))) i
      ∃ loc : zmodFiniteTypeLocallyConstant 2 W A,
        ∀ (v : Valuation (RatFunc (K₀)) ℤᵐ⁰), Function.Surjective v →
        ∀ (O : ValuationSubring (GenericPoint (K₀))), O.comap (algebraMap (RatFunc (K₀)) _) = v.valuationSubring →
        ∀ u : ℝ, 0 < u → upperAt (RatFunc (K₀)) O u ≤ (residualBinaryCurveAction A loc (K₀) j).ker

theorem integralPhaseProjectionTameOn_of_bound (D : ℕ) (large : D < ringChar k)
    (bound : integralProjectedCell_binaryStalkBound p n s a (h₀) D)
    (θ : IntegralPatternRing (p+n+2) b s →+* (K₀)) (P : PrimeSpectrum (Poly (K₀) (p+1))) (d : Poly (K₀) (p+1))
    (loc : integralProjectedCellKummerLisseOn p n s a (h₀) (ZMod 2) θ P d) :
    integralPhaseProjectionTameOn p n s a θ P d := by
  intro W _ _ j _ c inside Z t f sq i
  let point := curveGeometricGenericPoint (K₀) j
  let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  let : CharP (K₀) (ringChar k) := charP_of_injective_algebraMap (algebraMap k (K₀)).injective _
  have on := loc W c inside Z t f sq i
  have lim := (bound W Z _ t f sq i point).2.trans_lt large
  refine ⟨on,fun v nv O above u pos ↦ ?_⟩
  exact residualBinaryCurve_upperKernel _ on (K₀) j lim v nv O above pos

end Projection

open MvPolynomial

/-- A bounded dense cut in the original parameter simultaneously
separates the reduced boundary and makes each binary projected curve
sheaf tame. Both bounds precede the finite field and every geometric
fibre; multiple roots in the original equation are allowed. -/
theorem boundedPhase_uniformResidualTameBoundary (b : ℕ) :
    ∃ M N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n), A.bounded b → M < ringChar k →
      ∃ (s : IntegralPatternFormat (signedGraphFormatBudget b)) (θ : IntegralPatternRing (p+n+2) _ s →+* Alg k),
        (∀ y : Vec (Alg k) (p+n+2), y ∈ jointSignedGraph A ↔
          ∃! a : {a // a ∈ s.2}, y ∈ principalEquationPoints (integralSignedCellIdeal s (p+n+2) a.val)
            (integralSignedCellDenominator s (p+n+2) a.val (integralSignedGraphWeightIndex p n)) θ) ∧
        ∀ Q : PrimeSpectrum (Poly (Alg k) p), ∃ (h : Poly (Alg k) p) (d : Poly (Alg k) (p+1)),
          h ∉ Q.asIdeal ∧ h.totalDegree ≤ N ∧ complexity {z | MvPolynomial.eval z h ≠ 0} (p+(N+1)+1) ∧
          d ∉ (phaseCylinderPrime Q).asIdeal ∧ d.totalDegree ≤ M ∧
          hasReducedPhaseBoundary (componentPhaseBoundaryPolynomial Q d) (Ideal.Quotient.mk Q.asIdeal h) ∧
          ∀ a ∈ s.2, integralPhaseProjectionTameOn p n s a θ (phaseCylinderPrime Q) d := by
  obtain ⟨m,families⟩ := boundedPhase_uniformKummerProjectionCut b 1 integralSignedGraphPhaseIndices (ZMod 2)
  obtain ⟨D,stalks⟩ := boundedPhase_binaryStalksBound b 1 integralSignedGraphPhaseIndices
  obtain ⟨N,cuts⟩ := phaseBoundary_uniformReducedEtaleCut m
  refine ⟨max D (max 2 m),N,fun k _ _ p n A size large ↦ ?_⟩
  have fact : (m.factorial : k) ≠ 0 := by
    rw [Ne,ringChar.spec]
    exact (CharP.char_is_prime k (ringChar k)).dvd_factorial.not.mpr (by omega)
  have good : (m.factorial : Alg k) ≠ 0 := by
    rw [←map_natCast (algebraMap k (Alg k))]
    simpa only [map_zero] using (algebraMap k (Alg k)).injective.ne fact
  obtain ⟨s,θ,parts,on⟩ := families k p n A size (by omega)
  refine ⟨s,θ,parts,fun Q ↦ ?_⟩
  obtain ⟨d,live,deg,_,loc⟩ := on (phaseCylinderPrime Q)
  obtain ⟨h,hn,hd,cx,reduced⟩ := cuts (Alg k) p Q d deg live good
  refine ⟨h,d,hn,hd,cx,live,by omega,reduced,fun a ha ↦ ?_⟩
  exact integralPhaseProjectionTameOn_of_bound p n s a D (by omega) (stalks p n size.1.1 s a) θ _ d (loc a ha)

end DimensionGrowth.Fourier
