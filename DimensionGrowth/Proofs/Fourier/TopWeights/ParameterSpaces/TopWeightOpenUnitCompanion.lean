/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightCoefficientUnitSpectrum
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesCtf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.StalkFrobeniusCharpoly
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTracePow

/-! For a global rational representation with unit-circle spectrum on an
open, its restricted dual represents a single real companion on that open. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
attribute [local instance] SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (B : BigEtaleSite.{0}) {X U : B.Scheme} [IsNoetherian X.obj] [IsNoetherian U.obj]
  [ConnectedSpace X.obj] {k : Type} [Field k] [Finite k] (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  (j : U ⟶ X) [IsOpenImmersion (B.inclusion.map j)] (x : GeometricPoint X.obj)
  {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ} (ρ : EtaleFundamentalGroup X.obj x →* GL (Fin r) ℚ_[ℓ])
  (ct : Continuous ρ) (ι : ℚ_[ℓ] →+* ℂ)
local notation "u" => B.inclusion.map j
local notation "F" σ:arg c:arg => LAdicSheaf.inverseImage j (LAdicSheaf.representationSheaf B X x (σ) (c))
local notation "Fr" y:arg => geometricFrobeniusFamily f x (y)
local notation "T" S:arg a:arg => LAdicSheaf.rationalStalkFrobenius B U ℓ (S) (a).val
  (finite_residueField (u ≫ f) (a).val (a).property)

private theorem restrictedRepresentation_charpoly (a : closedPoints U.obj)
    (closed : (u) a.val ∈ closedPoints X.obj) :
    (T (F ρ ct) a).charpoly = (ρ (Fr ⟨(u) a.val,closed⟩)).val.charpoly := by
  have eq := Nat.card_congr (asIso ((u).residueFieldMap a.val)).commRingCatIsoToRingEquiv.toEquiv.symm
  exact (LAdicSheaf.charpoly_rationalStalkFrobenius_inverseImage B ℓ j _ a.val _ _ eq).trans
    (charpoly_rationalStalkFrobenius_representationSheaf_eq B X x f ρ ct ⟨_,closed⟩)

/-- Unit roots on precisely the open suffice for both Weil II assumptions
there, with the restricted contragredient as companion. -/
theorem openUnitRepresentation_weights (q : ℕ)
    (unitRoots : ∀ y : closedPoints X.obj, y.val ∈ Set.range (u).base →
      ∀ z, ((ρ (Fr y)).val.charpoly.map ι).IsRoot z → ‖z‖ = 1) :
    LAdicSheaf.IsPointwiseMixedOfWeightLE B U ℓ (u ≫ f) (F ρ ct) q ι 0 ∧
      LAdicSheaf.IsIotaRealizable B U ℓ (u ≫ f) (F ρ ct) ι := by
  have : JacobsonSpace X.obj := LocallyOfFiniteType.jacobsonSpace f
  have : JacobsonSpace (B.inclusion.obj X) := ‹JacobsonSpace X.obj›
  have closed (a : closedPoints U.obj) : (u) a.val ∈ closedPoints X.obj :=
    (u).closedPoints_subset_preimage_closedPoints a.property
  let image (a : closedPoints U.obj) : closedPoints X.obj := ⟨_,closed a⟩
  have unit (a : closedPoints U.obj) := unitRoots (image a) ⟨a.val,rfl⟩
  refine ⟨fun a z hz ↦ ⟨0, le_rfl, ?_⟩,?_⟩
  · rw [restrictedRepresentation_charpoly B f j x ρ ct a (closed a)] at hz
    simpa using unit a z hz
  let σ := contragredient ρ
  have cσ := continuous_contragredient ct
  refine ⟨F σ cσ,(LAdicSheaf.representationSheaf_isLisse B X x σ cσ).inverseImage j,?_⟩
  intro a n _
  let g := Fr (image a)
  rw [trace_pow_eq_of_charpoly_eq _ _ (restrictedRepresentation_charpoly B f j x ρ ct a (closed a)),
    trace_pow_eq_of_charpoly_eq _ _ (restrictedRepresentation_charpoly B f j x σ cσ a (closed a)), map_add]
  have h := map_trace_inv_transpose_pow_of_norm_sq ι (ρ g).isUnit (Q:=1)
    (fun z hz ↦ by rw [unit a z hz,one_pow]) n
  change ι (((ρ g).val ^ n).trace) + ι (((σ g).val ^ n).trace) ∈ _
  change ι _ + ι ((((ρ g)⁻¹.val)ᵀ ^ n).trace) ∈ _
  rw [Matrix.coe_units_inv,h]
  simp only [Complex.ofReal_one,one_pow,inv_one,one_mul]
  exact ⟨2 * (ι (((ρ g).val ^ n).trace)).re, by rw [Complex.add_conj]⟩

end DimensionGrowth
