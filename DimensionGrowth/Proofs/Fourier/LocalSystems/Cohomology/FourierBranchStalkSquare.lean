/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupPunctureFibre
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierBranchEtaleDifferent
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTameGaloisKernel
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTameKernelDifferent
import StacksFrontier.Topology.Sheaves.Modules.Differentials.Stalk

/-! Local multiplicities through a square identifying the stalks with
integer rings in another presentation of the same function fields. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped Classical
namespace DimensionGrowth.Fourier
open CurveRamification Stacks.Discriminant Stacks.DiscreteValuationRing.Ramification
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The stalk identified with a prescribed ring of integers by the *given*
function-field equivalence, with its embeddings recorded. -/
theorem exists_stalkRingEquiv_of_comap {X : Scheme.{0}} [IsIntegral X] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] {L : Type} [Field L]
    (e : X.functionField ≃+* L) (O : ValuationSubring L)
    (h : stalkFunctionValuation X x = O.comap e.toRingHom) :
    ∃ c : X.presheaf.stalk x ≃+* O, ∀ a, (c a : L) = e (algebraMap (X.presheaf.stalk x) X.functionField a) := by
  let s := IsDiscreteValuationRing.equivValuationSubring (A := X.presheaf.stalk x) (K := X.functionField)
  let t : stalkFunctionValuation X x →+* O := e.toRingHom.restrict _ _ (fun z hz ↦ ValuationSubring.mem_comap.mp (h ▸ hz))
  have ht : Function.Bijective t := by
    refine ⟨fun u v hv ↦ Subtype.ext (e.injective (congrArg Subtype.val hv)),?_⟩
    rintro ⟨z,hz⟩
    refine ⟨⟨e.symm z,?_⟩,Subtype.ext (e.apply_symm_apply z)⟩
    rw [h]
    exact ValuationSubring.mem_comap.mpr (by simpa using hz)
  exact ⟨s.trans (RingEquiv.ofBijective t ht),fun _ ↦ rfl⟩

/-- Finiteness of the Kähler module transfers along a square of ring isomorphisms. -/
theorem finiteKaehler_of_stalkSquare {A B A' B' : Type} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] [Algebra A B] [Algebra A' B']
    (a : A ≃+* A') (b : B ≃+* B') (h : ∀ r, b (algebraMap A B r) = algebraMap A' B' (a r))
    [Module.Finite B Ω[B⁄A]] : Module.Finite B' Ω[B'⁄A'] := by
  let : Algebra B B' := b.toRingHom.toAlgebra
  let : Module B Ω[B'⁄A'] := Module.compHom _ b.toRingHom
  have : IsScalarTower B B' Ω[B'⁄A'] := .of_algebraMap_smul fun _ _ ↦ rfl
  let e := SheafOfModules.kaehlerDifferentialRingEquiv a b h
  have : Module.Finite B Ω[B'⁄A'] := Module.Finite.equiv e
  exact Module.Finite.of_restrictScalars_finite B B' _

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X)
variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    (a : Y.presheaf.stalk (f x) ≃+* A) (b : X.presheaf.stalk x ≃+* B)
    (h : ∀ r, b (f.stalkMap x r) = algebraMap A B (a r))

include h in
/-- The two geometric integers in Riemann-Hurwitz computed on the identified
local rings. This uses no module-finiteness hypothesis on B over A. -/
theorem branchStalkSquare_multiplicities :
    ∃ _fin : Module.Finite B Ω[B⁄A],
      differentMultiplicity f x = (Module.length B (B ⧸ fittingIdeal (R:=B) (M:=Ω[B⁄A]) 0)).toNat ∧
      index f x = ramificationIdx A B := by
  let := (f.stalkMap x).hom.toAlgebra
  have := essFiniteType_stalkMap f x
  have fin := finiteKaehler_of_stalkSquare a b h
  refine ⟨fin,?_,?_⟩
  · let : Algebra (X.presheaf.stalk x) B := b.toRingHom.toAlgebra
    let : Algebra (Y.presheaf.stalk (f x)) A := a.toRingHom.toAlgebra
    let : Algebra (Y.presheaf.stalk (f x)) B := (b.toRingHom.comp (f.stalkMap x).hom).toAlgebra
    have : IsScalarTower (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) B := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower (Y.presheaf.stalk (f x)) A B := .of_algebraMap_eq h
    have : Algebra.FormallyUnramified (Y.presheaf.stalk (f x)) A := .of_surjective (Algebra.ofId _ _) a.surjective
    have : Algebra.FormallyEtale (X.presheaf.stalk x) B := .of_equiv (AlgEquiv.ofCommutes b (fun _ ↦ rfl))
    have fit := fittingDifferent_etaleSquare (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) A B
    unfold differentMultiplicity
    rw [stalk_kaehlerDifferent_eq_fittingIdeal,←fit]
    exact congrArg ENat.toNat (Module.quotient_length_eq_of_ringEquiv b _)
  · exact Stacks.DiscreteValuationRing.EppLevelInduction.ramificationIdx'_maximalIdeal_eq_of_ringEquiv_square
      a b (fun t ↦ (h t).symm)

end DimensionGrowth.Fourier
