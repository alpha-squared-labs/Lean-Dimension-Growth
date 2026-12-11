/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightCommonRealizableOpen
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightExcisionOpenRows

/-! The open and the closed source pieces in the compact localization
sequence may obtain their realizability on distinct parameter opens. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 210000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {U Z X Y : Scheme.{0}} [IsNoetherian U] [IsNoetherian Z] [IsNoetherian X] [IsNoetherian Y] [IsIntegral Y] [IsNormal Y]
    (u : U ⟶ X) [IsOpenImmersion u] (z : Z ⟶ X) [IsClosedImmersion z] (cover : Set.range u.base = (Set.range z.base)ᶜ)
    (g : X ⟶ Y) [IsSeparated g] [LocallyOfFiniteType g] (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (J : CompactificationOf (Over.mk g)) (L : CompactificationOf (Over.mk (u ≫ g))) (M : CompactificationOf (Over.mk (z ≫ g)))
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X) (tors : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0)
local notation "O" => ↥(characterOrder ι ψ)
local notation "left" q:arg => restrictedCompactRow u g L D (q)
local notation "right" q:arg => restrictedCompactRow z g M D (q)
local notation "total" q:arg => D ⋙ lowerShriekHomology (O) g J (q)

include cover tors in
/-- Independent dense opens and independently marked companions for the open
and closed parts yield the original ambient compact rows on one nonempty
affine parameter open, simultaneously in all integer degrees. -/
theorem characterExcision_denseCompactRows
    (openGood : ∃ (V : Y.Opens) (ir : IrreducibleSpace V.toScheme), letI := ir
      ∃ v : GeometricPoint V.toScheme, ∀ q : ℤ, finiteRealizableOnOpen ι ψ f (left q) V v)
    (closedGood : ∃ (V : Y.Opens) (ir : IrreducibleSpace V.toScheme), letI := ir
      ∃ v : GeometricPoint V.toScheme, ∀ q : ℤ, finiteRealizableOnOpen ι ψ f (right q) V v) :
    ∃ W : Y.Opens, IsAffineOpen W ∧ (W : Set Y).Nonempty ∧ ∀ [IrreducibleSpace W.toScheme] (x : GeometricPoint W.toScheme) (q : ℤ),
      finiteRealizableOnOpen ι ψ f (total q) W x := by
  let E : Bool → ℤ → ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) Y
    | false, q => left q
    | true, q => right q
  have pieces (a : Bool) : ∃ (V : Y.Opens) (ir : IrreducibleSpace V.toScheme), letI := ir
      ∃ v : GeometricPoint V.toScheme, ∀ q, finiteRealizableOnOpen ι ψ f (E a q) V v := by
    cases a with
    | false => exact openGood
    | true => exact closedGood
  obtain ⟨W,aff,ne,row⟩ := exists_common_finiteRealizableOpen ι ψ f E pieces
  refine ⟨W,aff,ne,?_⟩
  intro ir x q
  exact characterExcision_onOpen ι ψ u z cover g J L M D tors W isGeometricallyUnibranch_of_isNormal x (W.ι ≫ f)
    (fun i ↦ (row x false i).1) (fun i ↦ (row x true i).1) q (row x false q).2 (row x true q).2

include cover tors in
/-- For a single prescribed row, only the two companions in that degree
are needed. All other rows enter through their finite lisse precision. -/
theorem characterExcision_denseCompactRow (i : ℤ)
    (A B : Y.Opens) [IrreducibleSpace A.toScheme] [IrreducibleSpace B.toScheme] (a : GeometricPoint A.toScheme) (b : GeometricPoint B.toScheme)
    (lo : ∀ q : ℤ, FiniteLissePrecisionAt ι ψ a ((left q) ⋙ etaleModuleInverseImage (O) A.ι))
    (lc : ∀ q : ℤ, FiniteLissePrecisionAt ι ψ b ((right q) ⋙ etaleModuleInverseImage (O) B.ι))
    (ro : isRealizableCharacterTower ι ψ a (A.ι ≫ f) ((left i) ⋙ etaleModuleInverseImage (O) A.ι))
    (rc : isRealizableCharacterTower ι ψ b (B.ι ≫ f) ((right i) ⋙ etaleModuleInverseImage (O) B.ι)) :
    ∃ W : Y.Opens, IsAffineOpen W ∧ (W : Set Y).Nonempty ∧ ∀ [IrreducibleSpace W.toScheme] (x : GeometricPoint W.toScheme),
      finiteRealizableOnOpen ι ψ f (total i) W x := by
  have ne (C : Y.Opens) [irC : IrreducibleSpace C.toScheme] : (C : Set Y).Nonempty := by
    obtain ⟨w⟩ := irC.toNonempty
    exact ⟨w.val,w.property⟩
  obtain ⟨w,hw⟩ := nonempty_preirreducible_inter A.isOpen B.isOpen (ne A) (ne B)
  obtain ⟨W,aff,hW,sub⟩ := exists_isAffineOpen_mem_and_subset (show w ∈ A ⊓ B from hw)
  have wa : W ≤ A := le_trans sub inf_le_left
  have wb : W ≤ B := le_trans sub inf_le_right
  refine ⟨W,aff,⟨w,hW⟩,?_⟩
  intro ir x
  exact characterExcision_onOpen ι ψ u z cover g J L M D tors W isGeometricallyUnibranch_of_isNormal x (W.ι ≫ f)
    (fun q ↦ finiteLissePrecisionOnOpen_of_le ι ψ (left q) W A wa x a (lo q))
    (fun q ↦ finiteLissePrecisionOnOpen_of_le ι ψ (right q) W B wb x b (lc q)) i
    (finiteRealizableOnOpen_of_le ι ψ f (left i) W A wa x a ⟨lo i,ro⟩).2
    (finiteRealizableOnOpen_of_le ι ψ f (right i) W B wb x b ⟨lc i,rc⟩).2

end DimensionGrowth.Deligne
