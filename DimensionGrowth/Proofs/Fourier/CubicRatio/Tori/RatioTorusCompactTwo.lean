/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
import all DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusArtinSchreierCoinvariants
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioAffineSchemeGroup
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierRepresentedCurveTop
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveCompactFiniteness
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleDerivedFunctors
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GroupCohomology.DiscreteModules

/-! The second compact group of the finite-coefficient twisted local system on either ratio curve,
computed on a smooth proper model. This is the curve-duality step on the punctured binary cubic
ratio line and the regular-pencil ratio conic (the count with a plane in the base and its use in
the six-variable regular-pencil count). -/
public noncomputable section
open CategoryTheory AlgebraicGeometry CommAlgCat Polynomial
open Stacks.EtaleCohomology Stacks.GroupCohomology
open scoped Stacks.DiscreteModuleTopology
namespace DimensionGrowth
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
local instance ratioCompactEnoughInjectives (C : Type) [Ring C] (Y : Scheme.{0}) :
    EnoughInjectives (EtaleModules.{0,0} C Y) := etaleModules_enoughInjectives.{0,0} C Y

private theorem traceCoinvariants_comp_subsingleton {C G H V : Type*}
    [Field C] [Group G] [Group H] [AddCommGroup V] [Module C V]
    (σ : Representation C G V) (e : H ≃* G) [Subsingleton σ.Coinvariants] :
    Subsingleton (Stacks.Trace.coinvariants (σ.comp e.toMonoidHom)) := by
  let q := Stacks.Trace.coinvariantsMk (σ.comp e.toMonoidHom)
  let l := Representation.Coinvariants.lift σ q (fun g ↦ LinearMap.ext fun v ↦ by
    obtain ⟨h,rfl⟩ := e.surjective g
    exact Stacks.Trace.coinvariantsMk_group_action (σ.comp e.toMonoidHom) h v)
  exact (show Function.Surjective l from fun y ↦ by
    obtain ⟨v,rfl⟩ := (Submodule.mkQ_surjective _) y
    exact ⟨Representation.Coinvariants.mk σ v,rfl⟩).subsingleton

variable {K : Type} [Field K] [IsAlgClosed K] (U : K) (conic : Bool)
local notation "R" => LaurentPolynomial K
local notation "S" => ratioTorusSource U conic
local notation "ρ" => AdjoinRoot.root (Polynomial.X^2-(Polynomial.X-Polynomial.C (ratioTorusCoefficient U conic)))
variable [IsDomain (ratioTorusSource U conic)]
local notation "Ω" => AlgebraicClosure (FractionRing (S))
local notation "Y" => Spec (.of (S))
local notation "x" => ratioAffineSchemePoint (S) (Ω)
local notation "Γ" => EtaleFundamentalGroup (Y) (x)
local notation "B" => BigEtaleSite.ofSet ({(Y)} : Set Scheme.{0})
local notation "Z" => (B).obj (Y) (BigEtaleSite.contains_ofSet _ (Set.mem_singleton _))
local instance ratioCurveSiteConnected : ConnectedSpace (Z).obj := by
  let _ : IrreducibleSpace (PrimeSpectrum (S)) := PrimeSpectrum.irreducibleSpace
  exact IrreducibleSpace.connectedSpace (PrimeSpectrum (S))

variable {k : Type} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
  [Algebra (ZMod p) k] [Algebra k (LaurentPolynomial K)]
  (κ : K) {C : Type} [Field C] [Fintype C] (ψ : AddChar k C)
  {V : Type 1} [AddCommGroup V] [Module C V] [Module.Finite C V]
variable (torusRep : Representation C (Aut (FiniteEtale.fiber.{0} (LaurentPolynomial K)
  (AlgebraicClosure (FractionRing (ratioTorusSource U conic))))) V)
local notation "T" => ratioTorus_affineTwistedPullback U conic (algebraMap (R) (S) (LaurentPolynomial.C κ)*(ρ)) ψ torusRep
local notation "e" => ratioAffineSchemeGroup (S) (Ω)
/-- The original affine representation, transported to the scheme fundamental group. -/
def ratioTorusTwistedSchemeRepresentation : Representation C (Γ) V :=
  (T).comp (e).toMonoidHom

local notation "σ" => ratioTorusTwistedSchemeRepresentation U conic κ ψ torusRep
variable (orbits : ∀ v : V, @Continuous _ V inferInstance ⊥ (fun g ↦ torusRep g v))

omit [IsAlgClosed K] [Fintype C] [Module.Finite C V] in
include orbits in
private theorem ratioTorusTwistedActionContinuous :
    (actionOfRepresentation C (Γ) V (σ)).IsContinuous := by
  let : TopologicalSpace V := ⊥
  let : DiscreteTopology V := ⟨rfl⟩
  let : TopologicalSpace Cˣ := ⊥
  let : DiscreteTopology Cˣ := ⟨rfl⟩
  let r : S := algebraMap (R) (S) (LaurentPolynomial.C κ)*(ρ)
  let χ := ArtinSchreierTwist.affinePhaseCharacter k (Ω) r (ArtinSchreierTwist.affinePhaseLift k (Ω) r) ψ
  have hc : Continuous χ :=
    ArtinSchreierTwist.affinePhaseCharacter_continuous k (Ω) r _ ψ
  let base := finiteEtale_fiberMap (R) (S) (Ω)
  have hb := finiteEtale_fiberMap_continuous (R) (S) (Ω)
  have he := ratioAffineSchemeGroup_continuous (S) (Ω)
  apply (isContinuous_actionOfRepresentation_iff _).mpr
  intro v
  have pair : Continuous (fun g : Γ ↦ (χ ((e) g),torusRep (base ((e) g)) v)) :=
    (hc.comp he).prodMk ((orbits v).comp (hb.comp he))
  have sm : Continuous (fun z : Cˣ × V ↦ (z.1 : C) • z.2) := continuous_of_discreteTopology
  exact (sm.comp pair).isOpen_preimage {v} (isOpen_discrete _)

def ratioTorusTwistedContinuousModule : FiniteTypeContinuousModule.{0,1,1} C (Γ) :=
  ⟨ofRepresentation (σ) (ratioTorusTwistedActionContinuous U conic κ ψ torusRep orbits), show Module.Finite C V from inferInstance⟩

local notation "N" => ratioTorusTwistedContinuousModule U conic κ ψ torusRep orbits

/-- The represented finite local system on the small étale site of the actual
ratio source. -/
def ratioTorusTwistedSheaf : EtaleModules.{0,0} C (Y) :=
  (representationSheaf (B) (Z) (x) C).obj (N)

include p torusRep orbits in
/-- For every smooth proper integral compactification the represented twisted
local system has zero second compact cohomology. -/
theorem ratioTorus_twistedCompactTwo (hU : U≠0) (odd : (2:K)≠0) (hκ : κ≠0) (nt : ψ≠1)
    {P : Scheme.{0}} (q : P ⟶ Spec (.of K)) [IsIntegral P] [IsProper q] [Smooth q]
    (dim : topologicalKrullDim P = 1) (j : (Y) ⟶ P) [IsOpenImmersion j]
    (hfin : ((Set.range j.base)ᶜ).Finite) (hn : IsUnit ((Fintype.card C : ℕ) : K)) :
    Subsingleton ((((etaleModuleGlobalSections.{0,0} C P).rightDerivedPlus ((2 : ℕ) : ℤ)).obj
      ((etaleModuleExtensionByZero.{0,0} C j).obj ((representationSheaf (B) (Z) (x) C).obj (N))))) := by
  let := ratioTorus_kappaRootCoinvariants_of_nonzeroConstant (p:=p) U conic hU odd κ hκ ψ nt torusRep
  have : Subsingleton (Stacks.Trace.coinvariants (finiteTypeContinuousModuleRepresentation C (Γ) (N))) :=
    traceCoinvariants_comp_subsingleton (T) (e)
  let : NeZero ((Fintype.card C : ℕ) : K) := ⟨hn.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (Fintype.card C)
  exact (Fourier.representedCompactTwoCoinvariants q dim C (B) (Z) (x) hn hζ j hfin (N)).injective.subsingleton

include p torusRep orbits in
/-- The same vanishing in the project compact functor for any small
coefficient sheaf whose lift is the represented ratio twist. -/
theorem ratioTorus_twistedCompactTwo_small (hU : U≠0) (odd : (2:K)≠0) (hκ : κ≠0) (nt : ψ≠1)
    {P : Scheme.{0}} (q : P ⟶ Spec (.of K)) [IsIntegral P] [IsProper q] [Smooth q]
    (dim : topologicalKrullDim P = 1) (j : (Y) ⟶ P) [IsOpenImmersion j]
    (hfin : ((Set.range j.base)ᶜ).Finite) (hn : IsUnit ((Fintype.card C : ℕ) : K))
    (F : Sheaf (Y).smallEtaleTopology (ModuleCat.{0} C))
    (realize : (sheafCompose (Y).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} C)).obj F ≅
      ratioTorusTwistedSheaf U conic κ ψ torusRep orbits) :
    Limits.IsZero ((fourierCompactModuleFunctor j C 2).obj F) := by
  let D := etaleModuleGlobalSections.{0,0} C P
  let J := etaleModuleExtensionByZero.{0,0} C j
  have : Subsingleton ((D.rightDerivedPlus (2:ℤ)).obj (J.obj
      (ratioTorusTwistedSheaf U conic κ ψ torusRep orbits))) :=
    ratioTorus_twistedCompactTwo U conic κ ψ torusRep orbits (p:=p) hU odd hκ nt q dim j hfin hn
  let cmp := (Fourier.compactCurveDirectImageEquiv j C F 2).trans
    (((Stacks.DerivedIndexing.rightDerivedIso D 2).app (J.obj _) ≪≫
       (D.rightDerivedPlus (2:ℤ)).mapIso (J.mapIso realize)).toLinearEquiv.toAddEquiv)
  exact ModuleCat.isZero_iff_subsingleton.mpr cmp.injective.subsingleton

end DimensionGrowth
