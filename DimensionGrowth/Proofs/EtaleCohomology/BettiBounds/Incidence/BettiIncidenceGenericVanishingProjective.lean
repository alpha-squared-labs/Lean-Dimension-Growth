/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceGenericVanishingModels
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidencePivotExcisionProjective

/-! High-degree generic vanishing for one original spatial open of projective
space and one row of universal hyperplane parameters. Only the two cartesian
squares over the total parameter space have to be supplied. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme MvPolynomial
open Stacks.EtaleCohomology Stacks.ProjectiveCohomology

namespace DimensionGrowth.BettiPhaseGraph.GenericFlag

open BettiIncidenceBaseChange
attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- The given projective ambient space is a compactification of each
spatial open over the generic field. -/
def compactificationOfSpatialOpen {X P D : Scheme} (j : X ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ D) [IsProper p] : CompactificationOf (Over.mk (j ≫ p)) :=
  ⟨StructuredArrow.mk (Over.homMk j rfl : Over.mk (j ≫ p) ⟶ Over.mk p), inferInstanceAs (IsOpenImmersion j), inferInstanceAs (IsProper p)⟩

variable (k : Type) [Field k] (n : ℕ)
local notation "T" => MvPolynomial (Fin (n+1)) k
local notation "D" => Spec (.of T)
local notation "P" R:arg => AlgebraicGeometry.Proj (polyGrading R (n+1))
local notation "π" => projModelMap (n+1) (C : k →+* T)
local notation "τ" => projModelToSpec T (n+1)
local notation "c" => (incidenceComplement (projectiveIncidence (X : Fin (n+1) → T))).ι
local notation "A" => (incidenceComplement (projectiveIncidence (X : Fin (n+1) → T))).toScheme
local notation "S₀" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)

variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2:K)]
    [Algebra (Spec (.of (MvPolynomial (Fin (n+1)) k))).functionField K]
    [Algebra.IsAlgebraic (Spec (.of (MvPolynomial (Fin (n+1)) k))).functionField K]
local notation "g" => genericParameterMap (D) K
local notation "φ" => (Spec.preimage (g)).hom
local notation "δ" => projModelMap (n+1) (φ)
local notation "u₀" => (X : Fin (n+1) → T)
local notation "uₖ" => (φ) ∘ (u₀)
local notation "h" => (incidenceComplement (projectiveIncidence (uₖ))).ι
local notation "v" => specializedIncidenceComplementMap (T) K n (φ) (u₀)

omit [IsAlgClosed K] [NeZero (2:K)] [Algebra.IsAlgebraic (Spec (.of (MvPolynomial (Fin (n+1)) k))).functionField K] in
/-- The geometric generic coefficient vector is obtained by substituting
the coordinate functions into the generic parameter morphism. -/
theorem oneRowAmbientSquare :
    IsPullback (δ) (projModelToSpec K (n+1)) (τ) (g) := by
  have sq := (isPullback_projModelToSpec (T) K (n+1) (φ)).flip
  rwa [show Spec.map (CommRingCat.ofHom (φ)) = (g) from Spec.map_preimage _] at sq

/-- High compact cohomology of the original ordinary direct image from the
spatial hyperplane complement vanishes above the projective dimension.
The parameter is the actual geometric generic point of the single row.
Both the unsigned and signed sheaves can be used as the original module
on the spatial open. -/
theorem oneRow_genericCompactFibreGroup_zero_of_pivots
    {U B V : Scheme} (j : U ⟶ P k) [IsOpenImmersion j] (jT : B ⟶ P T) (χ : B ⟶ U)
    (sp : IsPullback χ jT j (π)) (b : V ⟶ B) (z : V ⟶ A) (opn : IsPullback b z jT (c))
    [LocallyOfFiniteType (jT ≫ τ)] [QuasiCompact (jT ≫ τ)] [IsSeparated (jT ≫ τ)]
    (J : CompactificationOf (Over.mk (jT ≫ τ))) (a : ℕ) (M : EtaleModules.{0,0} (ZMod (2^a)) U)
    (L : EtaleModules.{0,0} (ZMod (2^a)) V) (coeff : L ≅ (etaleModuleInverseImage.{0,0} (ZMod (2^a)) (b ≫ χ)).obj M)
    (pivots : ProjectivePivotExcisionAt k n (2^a)) (m : ℕ) (high : n+1 < m) :
    IsZero (compactFibreGroup (ZMod (2^a)) (jT ≫ τ) J (actualGenericParameterPoint (D) K).hom
      ((etaleModuleDerivedDirectImage.{0,0} (ZMod (2^a)) b).obj ((S₀).obj L)) (m:ℤ)) := by
  let Λ := ZMod (2^a)
  let F := (etaleModuleForgetAb.{0,0} Λ U).obj M
  let E := (extensionByZero.{0,0} j).obj F
  have ann : 2^a • 𝟙 E = 0 := by
    rw [← (extensionByZero.{0,0} j).map_id, ← (extensionByZero.{0,0} j).map_nsmul,
      finiteModule_underlying_annihilator (2^a) M, Functor.map_zero]
  have : IsOpenImmersion jT := MorphismProperty.of_isPullback sp inferInstance
  have : QuasiCompact (c) := projectiveComplement_quasiCompact k n
  have : QuasiCompact b := MorphismProperty.of_isPullback opn.flip inferInstance
  have : QuasiSeparated b := MorphismProperty.of_isPullback opn.flip (inferInstanceAs (QuasiSeparated (c)))
  let x := pullback.fst jT (δ)
  let jK := pullback.snd jT (δ)
  let τK := projModelToSpec K (n+1)
  let fK := jK ≫ τK
  let J' := compactificationOfSpatialOpen jK τK
  let b' := pullback.fst jK (h)
  let s := pullback.snd jK (h)
  have sq₁ := IsPullback.of_hasPullback jT (δ)
  have sq₂ := IsPullback.of_hasPullback jK (h)
  have spatial : IsPullback (x ≫ χ) jK j ((δ) ≫ π) := sq₁.paste_horiz sp
  have amb := oneRowAmbientSquare k n K
  have fibre : IsPullback x fK (jT ≫ τ) (g) := sq₁.paste_vert amb
  have : LocallyOfFiniteType fK := MorphismProperty.of_isPullback fibre inferInstance
  have : QuasiCompact fK := MorphismProperty.of_isPullback fibre inferInstance
  have : IsSeparated fK := MorphismProperty.of_isPullback fibre inferInstance
  have hyp := specializedIncidenceComplement_isPullback (T) K n (φ) (u₀)
  let e := genericSpatialSourceMap sq₁ opn hyp sq₂
  have tri : e ≫ b ≫ χ = b' ≫ x ≫ χ := by rw [← Category.assoc, genericSpatialSourceMap_fst, Category.assoc]
  exact compactFibreGroup_zero_of_genericSpatialChart K (jT ≫ τ) J b j (π) (c) (τ) x fK fibre J' b' e
    (genericSpatialSourceMap_isPullback sq₁ opn hyp sq₂) (uₖ) amb (h) (v) hyp s sq₂ (x ≫ χ) spatial
    (b ≫ χ) tri a L F (((etaleModuleForgetAb.{0,0} Λ V).mapIso coeff) ≪≫ forgottenSpatialInverseImageIso Λ (b ≫ χ) M)
    (fun l q hz => projectiveOpenImage_boundaryZero_of_pivots k n (2^a) pivots l E ann q hz) m high

end DimensionGrowth.BettiPhaseGraph.GenericFlag
