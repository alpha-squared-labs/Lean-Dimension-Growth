/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceGenericVanishingProjective

/-! The genuine algebraic geometric generic point and the binary complement
complex tested by the finite specialization of the Gysin morphism. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme MvPolynomial
open Stacks.EtaleCohomology Stacks.ProjectiveCohomology Topology

namespace DimensionGrowth.BettiPhaseGraph.GenericFlag

open BettiIncidenceBaseChange
attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable (k : Type) [Field k] (n : ℕ)
local notation "T" => MvPolynomial (Fin (n+1)) k
local notation "D" => Spec (.of T)
local notation "K" => AlgebraicClosure (D).functionField
local notation "P" R:arg => AlgebraicGeometry.Proj (polyGrading R (n+1))
local notation "π" => projModelMap (n+1) (C : k →+* T)
local notation "τ" => projModelToSpec T (n+1)
local notation "c" => (incidenceComplement (projectiveIncidence (X : Fin (n+1) → T))).ι
local notation "A" => (incidenceComplement (projectiveIncidence (X : Fin (n+1) → T))).toScheme

/-- The chosen geometric point of the one-row parameter scheme. -/
abbrev oneRowGenericPoint : GeometricPoint (D) := actualGenericParameterPoint (D) (K)

theorem oneRowGenericPoint_liesOver : (oneRowGenericPoint k n).LiesOver (genericPoint (D)) :=
  actualGenericParameterPoint_liesOver (D) (K)

theorem oneRowGenericPoint_mem : genericPoint (D) ∈ genericPoints (PrimeSpectrum (T)) := by
  rw [genericPoints_eq_singleton]
  exact Set.mem_singleton _

/-- The high-degree group required in the binary finite-specialization
theorem, for every original spatial module and its pullback to the total
parameter chart. The chosen point is algebraically closed. -/
theorem oneRow_genericBinaryComplement_zero_of_pivots [NeZero (2:k)]
    {U B V : Scheme} (j : U ⟶ P k) [IsOpenImmersion j] (jT : B ⟶ P T) (χ : B ⟶ U)
    (sp : IsPullback χ jT j (π)) (b : V ⟶ B) [IsOpenImmersion b] (z : V ⟶ A) (opn : IsPullback b z jT (c))
    [LocallyOfFiniteType (jT ≫ τ)] [QuasiCompact (jT ≫ τ)] [IsSeparated (jT ≫ τ)]
    (J : CompactificationOf (Over.mk (jT ≫ τ))) (M : EtaleModules.{0,0} (ZMod 2) U)
    (N : EtaleModules.{0,0} (ZMod 2) B) (coeff : N ≅ (etaleModuleInverseImage.{0,0} (ZMod 2) χ).obj M)
    (pivots : ProjectivePivotExcisionAt k n 2) (m : ℕ) (high : n+1 < m) :
    IsZero (compactFibreGroup (ZMod 2) (jT ≫ τ) J (oneRowGenericPoint k n).hom
      (binaryComplementComplex b N) (m:ℤ)) := by
  let F := (Spec.preimage (genericParameterMap (D) (K))).hom.comp (C : k →+* T)
  have : NeZero (2:(K)) := ⟨fun hz => (NeZero.ne (2:k)) (F.injective (by simpa only [map_ofNat, map_zero] using hz))⟩
  let L := (etaleModuleRestriction.{0,0} (ZMod 2) b).obj N
  let e := ((etaleModuleInverseImageRestrictionIso (ZMod 2) b).app N).symm ≪≫
    (etaleModuleInverseImage.{0,0} (ZMod 2) b).mapIso coeff ≪≫ ((etaleModuleInverseImageCompIso (ZMod 2) b χ).app M).symm
  exact oneRow_genericCompactFibreGroup_zero_of_pivots k n (K) j jT χ sp b z opn J 1 M L e pivots m high

end DimensionGrowth.BettiPhaseGraph.GenericFlag
