/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightSourcePieceBaseChange
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightGeometricRealizableRows

/-! Excision on a common cartesian parameter chart, transported back to
the finite-lisse levels and the original compact-row monodromy. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 290000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits

variable {k K : Type} [Field k] [Fintype k] [Field K] [Finite K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {U Z X Y U' Z' X' Y' : Scheme.{0}} [IsNoetherian U'] [IsNoetherian Z'] [IsNoetherian X'] [IsNoetherian Y']
    [IrreducibleSpace Y'] (unib : IsGeometricallyUnibranch Y') (y : GeometricPoint Y')
    (f : Y' ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    {u : U ⟶ X} {z : Z ⟶ X} {g : X ⟶ Y} {u' : U' ⟶ X'} [IsOpenImmersion u'] {z' : Z' ⟶ X'} [IsClosedImmersion z']
    (cover : Set.range u'.base = (Set.range z'.base)ᶜ) {g' : X' ⟶ Y'} [IsSeparated g'] [LocallyOfFiniteType g']
    {a : U' ⟶ U} {c : Z' ⟶ Z} {b : X' ⟶ X} {j : Y' ⟶ Y} (uSq : IsPullback a u' u b)
    (zSq : IsPullback c z' z b) (gSq : IsPullback b g' g j)
    (J : CompactificationOf (Over.mk g)) (L : CompactificationOf (Over.mk (u ≫ g))) (M : CompactificationOf (Over.mk (z ≫ g)))
    (J' : CompactificationOf (Over.mk g')) (L' : CompactificationOf (Over.mk (u' ≫ g'))) (M' : CompactificationOf (Over.mk (z' ≫ g')))
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X) (tors : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0)
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" v:arg => etaleModuleInverseImage.{0,0} (O) (v)
local notation "lf" T:arg => FiniteLissePrecisionAt ι ψ y (T)
local notation "real" T:arg => isRealizableCharacterTower ι ψ y f (T)
local notation "left" q:arg => restrictedCompactRow u g L D (q) ⋙ pull j
local notation "right" q:arg => restrictedCompactRow z g M D (q) ⋙ pull j
local notation "total" q:arg => (D ⋙ lowerShriekHomology (O) g J (q)) ⋙ pull j

include unib cover uSq zSq gSq J' L' M' tors in
/-- The two complementary source pieces may have their own compactifications.
Finite lissity in all rows and the two companions at the prescribed degree
suffice on the parameter chart to recover the ambient row there. -/
theorem characterExcision_onParameter (lo : ∀ q : ℤ, lf (left q)) (lc : ∀ q : ℤ, lf (right q))
    (i : ℤ) (ro : real (left i)) (rc : real (right i)) : lf (total i) ∧ real (total i) := by
  have : QuasiCompact g' := quasiCompact_of_compactSpace _
  have : QuasiCompact (u' ≫ g') := quasiCompact_of_compactSpace _
  have : QuasiCompact (z' ≫ g') := quasiCompact_of_compactSpace _
  have : LocallyOfFiniteType z' := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType z').mp inferInstance).2
  have : LocallyOfFiniteType (z' ≫ g') := MorphismProperty.comp_mem _ _ _ ‹LocallyOfFiniteType z'› ‹LocallyOfFiniteType g'›
  have kill (t : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 ((pull b).obj (D.obj t)) = 0 := by
    obtain ⟨m,pos,eq⟩ := tors t
    exact ⟨m,pos,by rw [←(pull b).map_id,←Functor.map_nsmul,eq,Functor.map_zero]⟩
  let o (q : ℤ) := (restrictedCompactRow_baseChangeIso uSq gSq L L' D tors q).symm
  let c' (q : ℤ) := (restrictedCompactRow_baseChangeIso zSq gSq M M' D tors q).symm
  obtain ⟨lt,rt⟩ := characterExcision_geometricRows ι ψ unib y f g' J' u' z' cover L' M' (D ⋙ pull b) kill
    (fun q ↦ FiniteLissePrecisionAt.of_iso ι ψ y (lo q) (o q)) (fun q ↦ FiniteLissePrecisionAt.of_iso ι ψ y (lc q) (c' q)) i
    (finiteRealizable_of_iso ι ψ unib y f (o i) (lo i) ro).2 (finiteRealizable_of_iso ι ψ unib y f (c' i) (lc i) rc).2
  exact finiteRealizable_of_iso ι ψ unib y f (compactRow_arbitraryBaseChangeIso gSq J J' D tors i) lt rt

end DimensionGrowth.Deligne
