/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierCharacterFibre

/-! Recognize a finite-coefficient character sheaf from the action at a
geometric generic point. The finite locally constant sheaf is on the
unrestricted small étale site used by compact cohomology. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
open Stacks.ConstantSheaf Stacks.GroupCohomology
namespace DimensionGrowth.BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every element of the fibre functor's automorphism group is induced by
an endomorphism of the chosen geometric point. -/
def geometricPointRealizesMonodromy {X : Scheme.{0}} [ConnectedSpace X] (s : GeometricPoint X) : Prop :=
  ∀ σ : EtaleFundamentalGroup X s, ∃ a : GeometricPoint.Hom s s, σ.asIso.hom = finiteEtaleFiberMap a

variable {R : Type} [CommRing R] [Finite R] (B : BigEtaleSite.{0}) (Y : B.Scheme)
    [ConnectedSpace Y.obj] (x s : GeometricPoint Y.obj) (path : finiteEtaleFiberFunctor s ≅ finiteEtaleFiberFunctor x)
local notation "π" => EtaleFundamentalGroup Y.obj x
local notation "Φ" => Scheme.pointSmallEtale s.hom
local notation "fiber" => (Φ).sheafFiber (A := ModuleCat.{1} R)
local notation "lisse" => lisseEtaleSheaf B Y x R

set_option maxRecDepth 2048 in
/-- If all elements are realized at a point, the scalar action on the actual
stalk determines the entire finite locally constant rank-one module sheaf. -/
theorem lisseCharacterIso_of_stalk (F : EtaleModules.{0,0} R Y.obj)
    (l : IsFiniteTypeLocallyConstant R Y.obj.smallEtaleTopology F)
    (basis : (fiber).obj F ≃ₗ[R] ULift.{1} R) (θ : (π) →* Rˣ) (opn : IsOpen (θ.ker : Set (π)))
    (realizes : geometricPointRealizesMonodromy s)
    (act : ∀ (a : GeometricPoint.Hom s s) (σ : EtaleFundamentalGroup _ s), σ.asIso.hom = finiteEtaleFiberMap a →
      ∀ v, (stalkEndomorphism a F).hom v = (θ (etaleFundamentalGroupMulEquiv path σ) : R) • v) :
    Nonempty (F ≅ (lisse).obj (characterContinuousModule R θ opn)) := by
  let D := finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite B Y x R
  let P := D.functor.obj ⟨F,l⟩
  let e : F ≅ (lisse).obj P := (ObjectProperty.ι _).mapIso (D.unitIso.app ⟨F,l⟩)
  let u := ((fiber).mapIso e).toLinearEquiv
  let b := (lisseEtaleSheafModuleFiberIso B Y x R path P).toLinearEquiv
  let z := u.trans b
  let m := z.symm.trans basis
  let Q := characterContinuousModule R θ opn
  have equivariant (g : π) (v : P.obj.obj.obj.V) :
      m ((P.obj.obj.obj.ρ g).asHom.hom v) = (Q.obj.obj.obj.ρ g).asHom.hom (m v) := by
    obtain ⟨σ,rfl⟩ := (etaleFundamentalGroupMulEquiv path).surjective g
    obtain ⟨a,ha⟩ := realizes σ
    obtain ⟨v,rfl⟩ := z.surjective v
    let h := (smallEtalePointHom Y.obj a).sheafFiber (A := ModuleCat.{1} R)
    have nat := ConcreteCategory.congr_hom (h.naturality e.hom) v
    have step : (stalkEndomorphism a ((lisse).obj P)).hom (u v) = u ((stalkEndomorphism a F).hom v) := nat
    have rep := ConcreteCategory.congr_hom (sheafFiber_comp_lisseEtaleSheafModuleFiberIso_hom
      B Y x R path a σ ha P) (u v)
    change b ((stalkEndomorphism a ((lisse).obj P)).hom (u v)) = (P.obj.obj.obj.ρ _).asHom.hom (z v) at rep
    rw [step,act a σ ha v,u.map_smul,b.map_smul] at rep
    change m ((P.obj.obj.obj.ρ _).asHom.hom (z v)) = (θ _ : R) • m (z v)
    rw [← rep,m.map_smul]
    rfl
  exact ⟨e ≪≫ (lisse).mapIso (finiteTypeContinuousModuleIsoOfLinearEquiv R m equivariant)⟩

end DimensionGrowth.BettiPhaseGraph
