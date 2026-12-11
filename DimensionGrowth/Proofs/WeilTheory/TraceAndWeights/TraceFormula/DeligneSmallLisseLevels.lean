/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneLisseCoefficientTower
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleStacksSiteCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.SmallEtaleSitePresentation
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UliftFunctorSheafification

/-! Descent of finite type local trivializations to the original small
coefficient modules on the arithmetic small étale site. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) (R : Type) [CommRing R]
local notation "J" => X.smallEtaleTopology
local notation "M" => ModuleCat.{0} R
local notation "N" => ModuleCat.{1} R
local notation "L" => ModuleCat.uliftFunctor.{1,0} R
local instance : HasLimitsOfSize.{0,0} (N) := hasLimitsOfSizeOfUnivLE _

local instance (V : X.Etale) : HasWeakSheafify ((J).over V) (N) :=
  letI := Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} (J) R V
  inferInstance

/-- Raising the module universe preserves sheafification on the original small étale site. -/
theorem smallEtaleModuleLift_preservesSheafification : (J).PreservesSheafification (L) := by
  let K := Scheme.AffineEtale.topology X
  let e := equivSmallModel.{0} X.AffineEtale
  let J₀ := e.inverse.inducedTopology K
  let a := Scheme.AffineEtale.Spec X
  have : (a.sheafPushforwardContinuous (N) K (J)).IsEquivalence :=
    Functor.isEquivalence_of_isOneHypercoverDense _ _ _ _
  have : (e.inverse.sheafPushforwardContinuous (M) J₀ K).IsEquivalence :=
    (e.sheafCongr K J₀ (M)).isEquivalence_functor
  have : (e.inverse.sheafPushforwardContinuous (N) J₀ K).IsEquivalence :=
    (e.sheafCongr K J₀ (N)).isEquivalence_functor
  have : J₀.PreservesSheafification (L) := inferInstance
  have : K.PreservesSheafification (L) :=
    GrothendieckTopology.PreservesSheafification.transport K J₀ e.inverse _ _
  exact GrothendieckTopology.PreservesSheafification.transport (J) K a _ _

attribute [local instance] smallEtaleModuleLift_preservesSheafification

/-- Finite type local constancy of a lifted module sheaf gives actual small local
constant values. The finite generation permits shrinking each trivializing module. -/
theorem smallModule_finiteLisse_of_lift (F : Sheaf (J) (M)) (G : Sheaf (J) (N))
    (e : (sheafCompose (J) (L)).obj F ≅ G)
    (h : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant R (J) G) :
    F.IsLocallyConstantIn (J) (ModuleCat.isFG R) := by
  apply (F.isLocallyConstantIn_iff (ModuleCat.isFG R)).mpr
  intro U
  obtain ⟨I, V, f, cov, triv⟩ := h U
  apply (J).superset_covering _ cov
  apply (Sieve.generate_le_iff _ _).mpr
  rintro _ _ ⟨i⟩
  obtain ⟨E,fg,⟨c⟩⟩ := triv i
  have : Module.Finite R E := fg
  have : Small.{0} E := Module.Finite.small R E
  let E₀ := ModuleCat.of R (Shrink.{0} E)
  let lift : (L).obj E₀ ≅ E :=
    (ULift.moduleEquiv.trans (Shrink.linearEquiv R E)).toModuleIso
  let over := (J).overPullback (N) (V i)
  let const := (constantSheaf (J) (M)).obj E₀
  let fullConst : (constantSheaf ((J).over (V i)) (N)).obj E ≅ over.obj ((constantSheaf (J) (N)).obj E) :=
    ((Over.forget (V i)).pushforwardContinuousSheafificationCompatibility (N) ((J).over (V i)) (J)).app
      ((Functor.const X.Etaleᵒᵖ).obj E)
  let smallConst : (sheafCompose (J) (L)).obj const ≅ (constantSheaf (J) (N)).obj E :=
    (constantCommuteCompose (J) (L)).app E₀ ≪≫ (constantSheaf (J) (N)).mapIso lift
  let big := over.mapIso e ≪≫ c.symm ≪≫ fullConst ≪≫ over.mapIso smallConst.symm
  apply (F.locallyConstantSieve_apply (ModuleCat.isFG R) (f i)).mpr
  refine ⟨E₀, Module.Finite.equiv (Shrink.linearEquiv R E).symm, ⟨ObjectProperty.isoMk _ ?_⟩⟩
  let liftDiagram := (Functor.whiskeringRight (Over (V i))ᵒᵖ (M) (N)).obj (L)
  exact liftDiagram.preimageIso ((sheafToPresheaf ((J).over (V i)) (N)).mapIso big)

/-- Forget the finite generation of the local models. -/
theorem smallModule_locallyConstant_of_lift (F : Sheaf (J) (M)) (G : Sheaf (J) (N))
    (e : (sheafCompose (J) (L)).obj F ≅ G)
    (h : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant R (J) G) :
    F.IsLocallyConstantIn (J) ⊤ :=
  (smallModule_finiteLisse_of_lift X R F G e h).mono (fun _ _ ↦ trivial)

/-- TauCeti's sieve of finite local trivializations agrees, after lifting
the coefficient universe, with the covering-family formulation used by Stacks. -/
theorem liftedModule_finiteTypeLocallyConstant (F : Sheaf (J) (M))
    (h : F.IsLocallyConstantIn (J) (ModuleCat.isFG R)) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant R (J) ((sheafCompose (J) (L)).obj F) := by
  intro U
  obtain ⟨I,V,f,hV⟩ := (F.locallyConstantSieve (ModuleCat.isFG R) U).exists_eq_ofArrows
  refine ⟨I,V,f,hV ▸ (F.isLocallyConstantIn_iff (ModuleCat.isFG R)).mp h U,fun i ↦ ?_⟩
  have mem : F.locallyConstantSieve (ModuleCat.isFG R) U (f i) := by
    rw [hV]
    exact Sieve.le_generate _ _ _ (Presieve.ofArrows.mk i)
  obtain ⟨E,fg,⟨e⟩⟩ := (F.locallyConstantSieve_apply (ModuleCat.isFG R) (f i)).mp mem
  have : Module.Finite R E := fg
  refine ⟨(L).obj E,Module.Finite.equiv (ULift.moduleEquiv : ULift.{1} E ≃ₗ[R] E).symm,⟨?_⟩⟩
  let over := (J).overPullback (N) (V i)
  let lift := (Functor.whiskeringRight (Over (V i))ᵒᵖ (M) (N)).obj (L)
  let c := ((Over.forget (V i)).pushforwardContinuousSheafificationCompatibility (N)
    ((J).over (V i)) (J)).app ((Functor.const X.Etaleᵒᵖ).obj ((L).obj E))
  exact c ≪≫ over.mapIso ((constantCommuteCompose (J) (L)).app E).symm ≪≫
    ObjectProperty.isoMk _ (lift.mapIso ((sheafToPresheaf ((J).over (V i)) (M)).mapIso e.symm))

end DimensionGrowth.Deligne
