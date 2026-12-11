/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilOrderSpecialization
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzGeometricPencilRealization
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonProperBaseChange

/-! The specialization range of Katz, Theorem 13, p. 885, on the stalks
of the actual proper pencil for every positive character-order precision. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleNearbyCycles EtaleSpecialization EtaleBaseChange
open BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard traitHenselian traitResidueClosed
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  {K : Type} [Field K] {n r : ℕ} (P : ProjectivePencil K n r)
local notation "M" => ModuleCat.{0} ℤ_[2]

/-- The finite character order as a constant dyadic module on the original
total space, followed by the ordinary higher direct image. -/
abbrev orderConstantHigherImage (m q : ℕ) :=
  ((push P.projection ℤ_[2]).rightDerived q).obj
    ((constantSheaf P.totalSpace.smallEtaleTopology (M)).obj
      (ModuleCat.of ℤ_[2] (characterOrderLevel ι ψ (m+1))))

variable (z : Alg K) {p : ℕ} [Fact p.Prime] [CharP K p] (odd : p ≠ 2)
local notation "sp" => (specializationAt (k := K) z).sheafFiber (A := M)

include odd in
/-- For singular support of dimension at most b and generic dimension at
most a, specialization is onto in degree a+b+1 and invertible above it,
already over the original finite character order viewed over ℤ₂. -/
theorem orderConstantHigherImage_range (m a b : ℕ) (hb : b ≤ a) (geom : P.memberGeometry z a b) :
    Epi ((sp).app (orderConstantHigherImage ι ψ P m (a+b+1))) ∧
    ∀ q : ℕ, a+b+1 < q → IsIso ((sp).app (orderConstantHigherImage ι ψ P m q)) := by
  have : Flat P.projection := geom.1
  have := MorphismProperty.pullback_snd (P := @IsProper) P.projection (trait (k := K) z) inferInstance
  let cmp := fun q ↦ specializationAt_finiteLevel_range P.projection z 2 (Marmon.proper_torsionBaseChange _)
    (Marmon.proper_torsionBaseChange _) (op m) q
  have sga := flatPencil_binary_specialization P.projection z (p := p) odd m a b hb geom.2.2 geom.2.1
  let change := fun q ↦ orderDirectImage_specialization ι ψ m P.projection q (specializationAt (k := K) z)
  constructor
  · apply (change (a+b+1)).1
    apply (ModuleCat.epi_iff_surjective _).mpr
    apply (cmp (a+b+1)).1.mpr
    have h : ((a+b+1 : ℕ) : ℤ) = (a:ℤ)+b+1 := by omega
    rw [h]
    exact sga.1
  · intro q h
    apply (change q).2
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact (cmp q).2.mpr (sga.2 q (by omega))

open EtaleCompactSections.HenselianPoint

include odd in
/-- On the generic stalk of these finite-order sheaves, all elements of
the local Galois group act trivially from the critical degree onwards. -/
theorem orderConstantHigherImage_inertia (m a b : ℕ) (hb : b ≤ a) (geom : P.memberGeometry z a b)
    (q : ℕ) (hq : a+b+1 ≤ q)
    (γ : Gal(AlgebraicClosure (FractionRing (PowerSeries (Alg K))) / FractionRing (PowerSeries (Alg K)))) :
    (galoisEnd (trait (k := K) z) (genericLift (Ω := Alg K)) γ).sheafFiber.app
      (orderConstantHigherImage ι ψ P m q) = 𝟙 _ := by
  let F := orderConstantHigherImage ι ψ P m q
  have range := orderConstantHigherImage_range ι ψ P z odd m a b hb geom
  have : Epi ((sp).app F) := by
    rcases hq.eq_or_lt with eq | lt
    · subst q
      exact range.1
    · have : IsIso ((sp).app F) := range.2 _ lt
      infer_instance
  apply (cancel_epi ((sp).app F)).mp
  rw [Category.comp_id]
  exact stalkMap_galois (trait (k := K) z) (genericLift (Ω := Alg K)) γ F

end DimensionGrowth.Katz.ProjectivePencil
