/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericMonodromy
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiLisseCharacterRecognition
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSmallLisseLevels
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCompactDegreeZero
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineFourierKernel

/-! Compare the project character sheaf with the lisse finite-ring kernel
used by the equation multiplier, on a normal integral affine scheme. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open ArtinSchreierTwist ArtinSchreierTwist.SchemeMonodromy
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R]
local notation "up" => ModuleCat.uliftFunctor.{1,0} R
local instance : HasColimitsOfSize.{0,0} (ModuleCat.{1} R) := hasColimitsOfSizeOfUnivLE _
local instance : HasLimitsOfSize.{0,0} (ModuleCat.{1} R) := hasLimitsOfSizeOfUnivLE _
local instance : HasColimitsOfSize.{0,0} AddCommGrpCat.{1} := hasColimitsOfSizeOfUnivLE _
local instance : PreservesColimitsOfSize.{0,0} (up) where
  preservesColimitsOfShape := ModuleCat.uliftFunctor_preservesColimitsOfShape R _
local notation "liftSheaf" X:arg => sheafCompose (Scheme.smallEtaleTopology X) (up)

/-- The stalk identification for a universe lift respects point endomorphisms. -/
theorem liftedFibre_pointMap {X : Scheme.{0}} (s : GeometricPoint X) (a : GeometricPoint.Hom s s)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :
    let Φ := Scheme.pointSmallEtale s.hom
    let u := smallEtalePointHom X a
    let b := (Φ.sheafFiberCompIso (up)).hom.app F
    u.sheafFiber.app ((liftSheaf X).obj F) ≫ b = b ≫ (up).map (u.sheafFiber.app F) := by
  intro Φ u b
  change u.presheafFiber.app (F.obj ⋙ up) ≫ (Φ.presheafFiberCompIso (up)).hom.app F.obj =
    (Φ.presheafFiberCompIso (up)).hom.app F.obj ≫ (up).map (u.presheafFiber.app F.obj)
  apply Φ.presheafFiber_hom_ext
  intro U t
  rw [← Category.assoc, AffineEtaleStalk.pointMap_germ, Φ.toPresheafFiber_presheafFiberCompIso_hom_app,
    ← Category.assoc, Φ.toPresheafFiber_presheafFiberCompIso_hom_app, ← (up).map_comp,
    AffineEtaleStalk.pointMap_germ]

variable {L A : Type} [Field L] [Fintype L] [CommRing A] [Algebra L A]
local notation "S" => Spec (CommRingCat.of A)
variable [ConnectedSpace (Spec (.of A))] [Finite R] (r : A) (χ : AddChar L R)
variable (B : BigEtaleSite.{0}) (hA : schemeSizeBelow B.cutoff (Spec (.of A)))
local notation "Y" => Stacks.ArtinSchreier.specObject A B hA
local notation "points" y:arg => (finiteEtaleFiberFunctor y).obj (Stacks.ArtinSchreier.cover L A r)
local notation "θ" y:arg p:arg => Stacks.ArtinSchreier.artinSchreierCharacter L A r χ y p
local notation "AS" y:arg p:arg => Stacks.ArtinSchreier.artinSchreierLevelSheaf L A r R χ B hA y p

omit [Finite R] in
private theorem finiteCharacter_transport {x y : GeometricPoint (S)}
    (t : finiteEtaleFiberFunctor y ≅ finiteEtaleFiberFunctor x) (p : points y) (o : points x)
    (σ : EtaleFundamentalGroup _ y) : (θ x o) (etaleFundamentalGroupMulEquiv t σ) = (θ y p) σ := by
  apply Units.ext
  simp only [Stacks.ArtinSchreier.artinSchreierCharacter_apply]
  rw [(Stacks.ArtinSchreier.torsorCover L A r).character_etaleFundamentalGroupMulEquiv t p o σ]

variable [Nontrivial A] (et : Algebra.Etale A (Cover L r))
local notation "F" => ArtinSchreierTwist.characterSheaf r et χ
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (f : A →+* Ω)
    (base : ∀ a : L, f (algebraMap L A a) = algebraMap L Ω a)
local notation "s" => basePoint f
local notation "Φ" => Scheme.pointSmallEtale (s).hom

include base in
/-- At a point realizing the fundamental group, the comparison is an
isomorphism on the whole scheme, with arbitrary Stacks reference point. -/
theorem multiplierCharacterSheafIso_of_point (realizes : geometricPointRealizesMonodromy (s))
    (x : GeometricPoint (S)) (o : points x) :
    Nonempty ((liftSheaf (S)).obj (F) ≅ AS x o) := by
  obtain ⟨t⟩ := nonempty_finiteEtaleFiberFunctorIso_of_connectedSpace (S) (s) x
  let p := fibreLift (k := L) r (s)
  let u := ((Φ).sheafFiberCompIso (up)).app (F)
  let b := multiplierFibre_characterEquiv r et f base χ p
  let e := u.toLinearEquiv.trans (ULift.moduleEquiv.trans b)
  have live := Deligne.liftedModule_finiteTypeLocallyConstant (S) R (F) (characterSheaf_isLocallyConstant r et χ)
  apply lisseCharacterIso_of_stalk B (Y) x (s) t _ live e (θ x o)
    (Stacks.ArtinSchreier.isOpen_ker_artinSchreierCharacter L A r R χ x o) realizes
  intro a σ hσ v
  rw [finiteCharacter_transport r χ t p o σ]
  apply u.toLinearEquiv.injective
  have eq := ConcreteCategory.congr_hom (liftedFibre_pointMap (s) a (F)) v
  let c : R := (θ (s) p) σ
  change u.hom ((stalkEndomorphism a ((liftSheaf (S)).obj (F))).hom v) =
    (up).map (stalkEndomorphism a (F)) (u.hom v) at eq
  rw [u.toLinearEquiv.map_smul]
  refine eq.trans (ULift.ext ?_)
  let z := (u.hom v).down
  have scalar := multiplierFibre_pointAction r et f base χ p p a σ hσ z
  let eval := characterStalkEvaluation r et χ f base
    (rootAtPoint r et f (siteLiftsEquiv f r et p))
  change (stalkEndomorphism a (F)).hom z = c • z
  apply eval.injective
  rw [eval.map_smul]
  exact scalar

/-- On a normal integral affine scheme the original finite-level sheaf is
the Stacks Artin–Schreier local system on the entire small étale site. -/
theorem multiplierCharacterSheafIso [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))]
    (x : GeometricPoint (S)) (o : points x) :
    Nonempty ((liftSheaf (S)).obj (F) ≅ AS x o) := by
  let K := (S).residueField (genericPoint (S))
  let Ω := AlgebraicClosure K
  let y := (algebraicClosureGeometricPoint K Ω).map ((S).fromSpecResidueField (genericPoint (S)))
  let g : A →+* Ω := (Spec.preimage y.hom).hom
  let : Algebra L Ω := (g.comp (algebraMap L A)).toAlgebra
  have eq : basePoint g = y := by
    have h : Spec.map (CommRingCat.ofHom g) = y.hom := Spec.map_preimage y.hom
    change (⟨Ω, Spec.map (CommRingCat.ofHom g)⟩ : GeometricPoint (S)) = y
    rw [h]
    rfl
  have realizes : geometricPointRealizesMonodromy (basePoint g) := by
    rw [eq]
    exact genericPoint_realizesMonodromy (S) (SeparableClosure K) Ω
  exact multiplierCharacterSheafIso_of_point r χ B hA et g (fun _ ↦ rfl) realizes x o

end DimensionGrowth.BettiPhaseGraph

