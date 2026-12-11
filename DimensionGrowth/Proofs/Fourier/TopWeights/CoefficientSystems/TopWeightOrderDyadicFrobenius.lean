/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightOrderDyadicTensor
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightRestrictionStalkLimit
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedMonodromyRoots
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightExactCoefficientActions
import all DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightExactCoefficientActions

/-! The entire rational Frobenius of the actual coefficient-order
representation at a closed point equals the dyadic Frobenius obtained
by restricting the original sheaves, taking stalks and then taking the
rational limit. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius Matrix
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
attribute [local instance] moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace

variable {k K : Type} [Field k] [Fintype k] [Field K] [Finite K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {X : Scheme.{0}} [IrreducibleSpace X] (unib : IsGeometricallyUnibranch X)
    (x : GeometricPoint X) (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X)
local notation "O" => ↥(characterOrder ι ψ)
local notation "E" => ↥(characterCoefficientField ι ψ)
local notation "act" => arithmeticMonodromyFraction (orderToCharacterField ι ψ) x D
local notation "dy" => etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) X
local notation "rat" => ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[2] ℚ_[2])
local notation "fieldRes" => ModuleCat.restrictScalars.{1} (algebraMap ℚ_[2] (E))
local notation "fiber" Λ:arg y:arg => (Scheme.pointSmallEtale (geometricPointAt X (y).val).hom).sheafFiber (A:=ModuleCat.{1} (Λ))
local notation "T" y:arg => (rat).obj (limit ((D ⋙ (dy)) ⋙ fiber ℤ_[2] y))
local notation "Fr" Λ:arg y:arg => frobeniusStalkFunctor (ModuleCat.{1} (Λ)) X (y).val
local notation "dyFr" y:arg => (rat).map (limMap (Functor.whiskerLeft (D ⋙ (dy)) (Fr ℤ_[2] y)))
local notation "lisse" => ∀ d, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (O) X.smallEtaleTopology (D.obj d)

private theorem composeIntertwining {C : Type*} [Category* C] {U V W : C} {a : U ⟶ U} {b : V ⟶ V} {c : W ⟶ W}
    (u : U ⟶ V) (v : V ⟶ W) (hu : a ≫ u = u ≫ b) (hv : b ≫ v = v ≫ c) :
    a ≫ (u ≫ v) = (u ≫ v) ≫ c := by rw [←Category.assoc,hu,Category.assoc,hv,Category.assoc]

include unib in
/-- A single rational module isomorphism carries the full closed-point
Frobenius of the restricted arithmetic representation to the rational
limit of the dyadic reduced stalks. No rank assumption is needed. -/
theorem characterMonodromy_closedDyadicIntertwiner (lc : lisse) (y : closedPoints X) :
    letI := finite_residueField f y.val y.property
    ∃ e : (fieldRes).obj (act).V ≅ T y,
      (fieldRes).map (((act).ρ (geometricFrobeniusFamily f x y)).asHom) ≫ e.hom = e.hom ≫ dyFr y := by
  have := finite_residueField f y.val y.property
  let V := limit (D ⋙ fiber (O) y)
  let m := limMap (Functor.whiskerLeft D (Fr (O) y))
  let n := limMap (Functor.whiskerLeft (D ⋙ (dy)) (Fr ℤ_[2] y))
  obtain ⟨u,hu⟩ := arithmeticMonodromyFraction_closedFrobenius (orderToCharacterField ι ψ) unib x D lc f y
  let v := (characterOrderDyadicTensorIso ι ψ).symm.app V
  let z := stalkLimitRestrictionIso (algebraMap ℤ_[2] (O)) D (geometricPointAt X y.val)
  have hz := stalkLimitRestrictionIso_frobenius (algebraMap ℤ_[2] (O)) D y.val
  have hi : (ModuleCat.restrictScalars (algebraMap ℤ_[2] (O))).map m ≫ z.inv = z.inv ≫ n := by
    apply (cancel_mono z.hom).mp
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    change _ = z.inv ≫ n ≫ z.hom
    rw [show n ≫ z.hom = _ from hz,Iso.inv_hom_id_assoc]
  let w := (rat).mapIso z.symm
  refine ⟨(fieldRes).mapIso u ≪≫ v ≪≫ w,?_⟩
  apply composeIntertwining
  · simpa only [Functor.mapIso_hom,Functor.map_comp] using (fieldRes).congr_map hu
  · apply composeIntertwining _ _ ((characterOrderDyadicTensorIso ι ψ).inv.naturality m)
    simpa only [w,Iso.symm_hom,Functor.mapIso_hom,Functor.comp_map,Functor.map_comp] using (rat).congr_map hi

local instance (M : ModuleCat.{1} (E)) : Module ℚ_[2] M := Module.compHom _ (algebraMap ℚ_[2] (E))
local instance (M : ModuleCat.{1} (E)) : IsScalarTower ℚ_[2] (E) M := IsScalarTower.of_compHom _ _ _

include unib f in
/-- A finite rational dyadic stalk supplies finite dimensionality of the
original coefficient-field arithmetic module. -/
theorem characterMonodromy_finite_of_dyadicStalk (lc : lisse) (y : closedPoints X)
    (fin : Module.Finite ℚ_[2] (T y)) : Module.Finite (E) (act).V := by
  obtain ⟨e,_⟩ := characterMonodromy_closedDyadicIntertwiner ι ψ unib x f D lc y
  have : Module.Finite ℚ_[2] (act).V := Module.Finite.equiv e.symm.toLinearEquiv
  exact Module.Finite.of_restrictScalars_finite ℚ_[2] (E) (act).V

include unib in
/-- The characteristic polynomial at every closed point, in any dyadic
field basis and order-field row basis, with all multiplicities. -/
theorem characterMonodromy_closedDyadicCharpoly (lc : lisse) {r d : ℕ}
    (b : Module.Basis (Fin d) ℚ_[2] (E)) (v : Module.Basis (Fin r) (E) (act).V) (y : closedPoints X) [Module.Finite ℚ_[2] (T y)] :
    letI := finite_residueField f y.val y.property
    ((restrictScalarsRep b (monodromyMatrixRepresentation (act) v) (geometricFrobeniusFamily f x y)).val).charpoly =
      (dyFr y).hom.charpoly := by
  have := finite_residueField f y.val y.property
  obtain ⟨e,he⟩ := characterMonodromy_closedDyadicIntertwiner ι ψ unib x f D lc y
  let g := geometricFrobeniusFamily f x y
  let c := coefficientActionCoordinates b v
  have : Module.Finite ℚ_[2] ((fieldRes).obj (act).V) := Module.Finite.equiv c
  have : Module.Finite ℚ_[2] (act).V := Module.Finite.equiv c
  have : Module.Finite ℚ_[2] (T y) := Module.Finite.equiv e.toLinearEquiv
  let m := (restrictScalarsRep b (monodromyMatrixRepresentation (act) v) g).val
  rw [← Matrix.charpoly_mulVecLin,← charpoly_intertwined e _ _ he]
  have eqn : c.conj m.mulVecLin = ((fieldRes).map (((act).ρ g).asHom)).hom := by
    apply LinearMap.ext
    intro w
    obtain ⟨z,rfl⟩ := c.surjective w
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
    exact coefficientActionCoordinates_mulVec b (act) v g z
  exact (c.charpoly_conj _).symm.trans (congrArg LinearMap.charpoly eqn)

end DimensionGrowth.Deligne
