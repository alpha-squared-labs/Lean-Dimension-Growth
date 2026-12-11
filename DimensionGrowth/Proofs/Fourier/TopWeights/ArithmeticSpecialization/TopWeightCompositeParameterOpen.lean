/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightCompositeRealizableRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightBaseChangedCompactRows

/-! Assemble the original composite compact row after restricting to
the parameter open on which the iterated rows and companions live. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
attribute [local instance] qsNoetherian

variable {k K : Type} [Field k] [Fintype k] [Field K] [Finite K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {X W Y X' W' Y' : Scheme.{0}} [IsNoetherian X'] [IsNoetherian W'] [IsNoetherian Y']
    [IrreducibleSpace Y'] (unib : IsGeometricallyUnibranch Y') (x : GeometricPoint Y')
    (f : Y' ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    {p : X ⟶ W} {g : W ⟶ Y} {u : X' ⟶ X} {v : W' ⟶ W} {j : Y' ⟶ Y}
    {p' : X' ⟶ W'} [IsSeparated p'] [LocallyOfFiniteType p'] {g' : W' ⟶ Y'} [IsSeparated g'] [LocallyOfFiniteType g']
    (sq : IsPullback u p' p v) (sq' : IsPullback v g' g j)
    (L : CompactificationOf (Over.mk p)) (J : CompactificationOf (Over.mk g)) (M : CompactificationOf (Over.mk (p ≫ g)))
    (L' : CompactificationOf (Over.mk p')) (J' : CompactificationOf (Over.mk g')) (M' : CompactificationOf (Over.mk (p' ≫ g')))
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X) (ht : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0)
local notation "O" => ↥(characterOrder ι ψ)
local notation "row" g:arg J:arg q:arg => lowerShriekHomology (O) (g) (J) (q)
local notation "pull" j:arg => etaleModuleInverseImage.{0,0} (O) (j)
local notation "lf" D:arg => FiniteLissePrecisionAt (S:=Y') ι ψ x (D)
local notation "real" D:arg => isRealizableCharacterTower (X:=Y') ι ψ x f (D)
local notation "rows" a:arg b:arg => ((D ⋙ row p L b) ⋙ row g J a) ⋙ pull j
local notation "total" i:arg => (D ⋙ row (p ≫ g) M i) ⋙ pull j

include unib ht sq sq' L' J' M' in
/-- On a cartesian parameter chart, finite lisse iterated rows and
their diagonal companions imply both assertions for the restriction
of the original composite compact row. -/
theorem characterComposite_onParameter (i : ℕ)
    (l : ∀ b : ℕ, b ≤ i → ∀ a : ℤ, lf (rows a b))
    (r : ∀ b : ℕ, b ≤ i → real (rows ((i:ℤ)-b) b)) :
    lf (total i) ∧ real (total i) := by
  have : QuasiCompact p' := quasiCompact_of_compactSpace _
  have : QuasiCompact g' := quasiCompact_of_compactSpace _
  have : QuasiCompact (p' ≫ g') := quasiCompact_of_compactSpace _
  let e (a b : ℤ) := compactRows_iteratedBaseChangeIso sq L L' D ht sq' J J' b a
  have h' (t : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 ((pull u).obj (D.obj t)) = 0 := by
    obtain ⟨m,pos,z⟩ := ht t
    exact ⟨m,pos,by rw [←(pull u).map_id,←Functor.map_nsmul,z,Functor.map_zero]⟩
  obtain ⟨lt,rt⟩ := characterComposite_compactRow ι ψ unib x f g' J' p' L' M' (D ⋙ pull u) h' i
    (fun b le a ↦ FiniteLissePrecisionAt.of_iso ι ψ x (l b le a) (e a b).symm)
    (fun b le ↦ (finiteRealizable_of_iso ι ψ unib x f (e ((i:ℤ)-b) b).symm (l b le _) (r b le)).2)
  exact finiteRealizable_of_iso ι ψ unib x f (compactRow_arbitraryBaseChangeIso (sq.paste_vert sq') M M' D ht i) lt rt

end DimensionGrowth.Deligne
