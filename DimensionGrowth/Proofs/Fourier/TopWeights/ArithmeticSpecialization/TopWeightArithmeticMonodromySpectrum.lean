/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightParameterFrobeniusPath
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedMonodromyRoots
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterMonodromyMatrices

/-! Finite dimensionality and the complete closed-point spectra of the
actual character-field matrix representation on an arithmetic chart. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] moduleCat_hasLimitsOfSize
attribute [local instance 2100] IrreducibleSpace.connectedSpace
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "L" => ↥(characterCoefficientField ι ψ)
local notation "Q" => orderToCharacterField ι ψ
local notation "rat" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} (O)) ⥤ _) ⋙ ModuleCat.extendScalars.{0,0,1} (Q)
local notation "sp" a:arg => Spec.map (CommRingCat.ofHom a)

section Finite
variable {Z : Scheme.{0}} [IrreducibleSpace Z] (hZ : IsGeometricallyUnibranch Z)
    (x y : GeometricPoint Z) (F : ℕᵒᵖ ⥤ Sheaf Z.smallEtaleTopology (ModuleCat.{1} (characterOrder ι ψ)))
local instance (W : Z.Etale) : HasSheafify (Z.smallEtaleTopology.over W) (ModuleCat.{1} (O)) :=
  Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} Z.smallEtaleTopology (O) W

include hZ in
/-- A single finite-dimensional rational geometric stalk gives finite
dimension of the arithmetic representation based at any geometric point. -/
theorem characterMonodromy_finite_of_stalk
    (lc : ∀ m, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (O) Z.smallEtaleTopology (F.obj m))
    (fin : Module.Finite (L) ((rat).obj (F ⋙ (Scheme.pointSmallEtale y.hom).sheafFiber))) :
    Module.Finite (L) (arithmeticMonodromyFraction (Q) x F).V := by
  let t := (nonempty_finiteEtaleFiberFunctorIso Z y x).some
  have := isIso_arithmeticMonodromyTowerToStalk hZ x F lc t
  let e := (rat).mapIso (asIso (arithmeticMonodromyTowerToStalk x F t))
  exact Module.Finite.equiv e.symm.toLinearEquiv
end Finite

variable {K R : Type} [Field K] [Finite K] [CommRing R] [Algebra K R]
    [IrreducibleSpace (Spec (.of R))] [LocallyOfFiniteType (Spec.algebraMap K R)]
    (hX : IsGeometricallyUnibranch (Spec (.of R))) (x : GeometricPoint (Spec (.of R)))
    (F : ℕᵒᵖ ⥤ Sheaf (Spec (.of R)).smallEtaleTopology (ModuleCat.{1} (characterOrder ι ψ)))
local notation "X₀" => Spec (.of R)
local notation "A₀" => arithmeticMonodromyFraction (Q) x F
local instance (W : (X₀).Etale) : HasSheafify ((X₀).smallEtaleTopology.over W) (ModuleCat.{1} (O)) :=
  Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} (X₀).smallEtaleTopology (O) W

include hX in
/-- The full root multiset of the order stalk at a surjective parameter
evaluation is the matrix multiset at its prescribed closed-point Frobenius. -/
theorem characterMonodromy_closedRoots
    (lc : ∀ m, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (O) (X₀).smallEtaleTopology (F.obj m))
    {r : ℕ} (v : Module.Basis (Fin r) (L) (A₀).V)
    {E : Type} [Field E] [Fintype E] [Algebra K E] (a : R →ₐ[K] E) (onto : Function.Surjective a)
    (p q : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^q) :
    characterOrderFrobeniusRoots ι ψ (Functor.whiskerLeft F (geometricFrobeniusStalkFunctor
      (ModuleCat.{1} (O)) (Alg E) p q card (sp a.toRingHom))) =
      (((monodromyMatrixRepresentation (A₀) v (geometricFrobeniusFamily (Spec.algebraMap K R) x
        (affineEvaluationClosedPoint a))).val).charpoly.map (ι.comp (characterCoefficientField ι ψ).subtype)).roots := by
  have : Module.Finite (L) (A₀).V := Module.Finite.of_basis v
  obtain ⟨t,ht⟩ := exists_parameterFrobeniusPath_eq_closed x a onto p q card
  obtain ⟨e,he⟩ := arithmeticMonodromyFraction_parameterFrobenius (Q) hX x F lc p q card (sp a.toRingHom) t
  rw [←ht,monodromyMatrixRepresentation_charpoly]
  exact characterOrderFrobeniusRoots_of_intertwiner ι ψ _ _ e he

end DimensionGrowth.Deligne
