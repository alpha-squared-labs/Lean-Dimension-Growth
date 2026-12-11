/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseDirectProjector
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierCharacterSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ProjectionFormula

/-! The geometric projector criterion for the Stacks Fourier phase local
system on a normal integral affine chart. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] (r : A)
    (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (unit : IsUnit (Fintype.card k : Λ))
    (sum_zero : ∑ a : k, ψ a = 0)
    (B : BigEtaleSite.{0}) (hA : schemeSizeBelow B.cutoff (Spec (.of A))) (x : GeometricPoint (Spec (.of A)))
    (o : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover k A r))
local notation "X₀" => Spec (.of A)
local notation "S₀" => EtaleModules.{0,0} Λ (X₀)
local notation "L" => Stacks.ArtinSchreier.artinSchreierLevelSheaf k A r Λ ψ B hA x o
local notation "U" => sheafCompose (X₀).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} Λ)
local notation "et" => (finiteEtale_fibre k A r).1
include unit sum_zero

/-- On the finite-coefficient Fourier kernel itself, a realization with
trivial inverse deck maps has zero value at a zero-sum character. -/
theorem etalePhase_zero_of_fixed {C : Type*} [Category* C] [Preadditive C] (F : (S₀) ⥤ C) [F.Additive]
    (fixed : ∀ a : k, F.map ((U).map (phaseInverseDeck r Λ a)) = 𝟙 _) : IsZero (F.obj (L)) := by
  obtain ⟨cmp⟩ := multiplierCharacterSheafIso r ψ B hA (et) x o
  have hz := phaseDirectImage_zero_of_fixed r Λ ψ unit ((U) ⋙ F) fixed sum_zero
  exact hz.of_iso (F.mapIso cmp).symm

omit unit sum_zero in
private def tensorFlipAdjunction {C : Type*} [Category* C] {T : C ⥤ C ⥤ C} {H : Cᵒᵖ ⥤ C ⥤ C}
    (adj : Stacks.Cohomology.ProjectionFormulaInternalHomOnRingedTopoi.TensorHomAdjunction T H) (K : C) :
    T.flip.obj K ⊣ H.obj (.op K) := Adjunction.mkOfHomEquiv {
    homEquiv := fun M N => (adj.homEquiv M K N).symm
    homEquiv_naturality_left_symm := fun _ _ => adj.homEquiv_naturality_source _ _
    homEquiv_naturality_right := fun {M N N'} f g => by
      apply (adj.homEquiv M K N').injective
      exact ((adj.homEquiv M K N').apply_symm_apply _).trans
        ((congrArg (· ≫ g) ((adj.homEquiv M K N).apply_symm_apply f)).symm.trans
          (adj.homEquiv_naturality_target ((adj.homEquiv M K N).symm f) g).symm) }

section Boundary
variable {Y : Scheme.{0}} (j : Spec (.of A) ⟶ Y) (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (.of A))))
    (w : GeometricPoint Y) (i : ℤ)
local notation "tensor" => etaleDerivedTensor.{0,0} Λ (X₀)
local notation "Rj" => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ j
local notation "H" => DerivedCategory.homologyFunctor (EtaleModules.{0,0} Λ Y) i
local notation "W" => (Scheme.pointSmallEtale w.hom).sheafFiber (A := ModuleCat.{1} Λ)

/-- The functor of the phase coefficient used in a boundary stalk: tensor
by the input complex, take Rj_*, then take Hⁱ and its geometric stalk. -/
def phaseBoundaryStalk : EtaleModules.{0,0} Λ (Spec (.of A)) ⥤ ModuleCat.{1} Λ :=
  DerivedCategory.singleFunctor (S₀) 0 ⋙ (tensor).flip.obj K ⋙ (Rj) ⋙ (H) ⋙ (W)

omit unit sum_zero [Field k] [Fintype k] [Algebra k A] [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))]
  [Nontrivial A] [Finite Λ] in
private theorem phaseBoundaryStalk_additive : (phaseBoundaryStalk Λ j K w i).Additive := by
  let adj := etaleTensorHomAdjunction.{0,0} Λ (X₀)
  let pairing := tensorFlipAdjunction adj K
  have := pairing.isLeftAdjoint
  have : PreservesBinaryBiproducts ((tensor).flip.obj K) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : ((tensor).flip.obj K).Additive := Functor.additive_of_preservesBinaryBiproducts _
  let := etaleModuleDerivedDirectImageUnboundedCommShift.{0,0} Λ j
  have := etaleModuleDerivedDirectImageUnbounded_isTriangulated.{0,0} Λ j
  unfold phaseBoundaryStalk
  infer_instance

/-- Applied to the ordinary derived direct image, the projector criterion
gives actual vanishing on a geometric cohomology stalk of the phase tensor. -/
theorem phaseBoundaryStalk_zero_of_fixed [IsOpenImmersion j]
    (fixed : ∀ a : k, (phaseBoundaryStalk Λ j K w i).map ((U).map (phaseInverseDeck r Λ a)) = 𝟙 _) :
    IsZero ((W).obj ((H).obj ((Rj).obj (((tensor).obj ((DerivedCategory.singleFunctor (S₀) 0).obj (L))).obj K)))) := by
  have := phaseBoundaryStalk_additive Λ j K w i
  exact etalePhase_zero_of_fixed r Λ ψ unit sum_zero B hA x o (phaseBoundaryStalk Λ j K w i) fixed

end Boundary
end DimensionGrowth.Fourier
