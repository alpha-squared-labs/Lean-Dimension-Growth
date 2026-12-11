/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricConstructiblePhaseRank
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientAnnihilator
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomology

/-! The integral coefficient diagram of `Claim.nonsplitOrthogonality` defines a diagram in the
bounded below torsion derived category, before taking its inverse limit. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology
namespace DimensionGrowth
open EtaleCompactSections EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
/-- Regard the chosen project compactification as a Stacks compactification
of the same structural morphism. -/
abbrev EndpointOrthogonality.stacksCompactification {X Y : Scheme.{0}} {f : X ⟶ Y} (C : TauCeti.Compactification f) :
    CompactificationOf (Over.mk f) :=
  let u : Over.mk f ⟶ Over.mk C.p := Over.homMk C.j C.obj.ι_π
  ⟨StructuredArrow.mk u, inferInstanceAs (IsOpenImmersion C.j), inferInstanceAs (IsProper C.p)⟩

namespace EndpointOrthogonality

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] (X : Scheme.{0})

abbrev liftedSingle :=
  sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R) ⋙
    DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R X) 0

/-- A positive integer annihilating the small sheaf suffices in every
cohomological degree of its coefficient-universe lift. -/
theorem liftedSingle_torsion (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (m : ℕ) (pos : 0 < m) (ann : m • 𝟙 F = 0) :
    isTorsionPlus.{0,0} R X ((liftedSingle R X).obj F) := by
  intro i V x
  let L := sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R)
  have : L.Additive := L.additive_of_preserves_binary_products
  let H := liftedSingle R X ⋙ DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} R X) i
  have : H.Additive := by dsimp [H, liftedSingle, L] at *; infer_instance
  refine ⟨⊤, X.smallEtaleTopology.top_mem V, fun W g _ ↦ ⟨m, pos, ?_⟩⟩
  let P := (sheafSections X.smallEtaleTopology (ModuleCat.{1} R)).obj (Opposite.op W)
  have : P.Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  let y := (H.obj F).obj.map g.op x
  exact congrArg (fun (u : P.obj (H.obj F) ⟶ P.obj (H.obj F)) ↦ u y)
    (coefficientAnnihilator_map P (coefficientAnnihilator_map H ann))

/-- Keep every transition map while restricting the lifted coefficient
diagram to the torsion subcategory. The annihilator may vary with the index. -/
def torsionCoefficientDiagram {J : Type*} [Category* J]
    (T : J ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (ann : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (T.obj t) = 0) :
    J ⥤ (isTorsionPlus.{0,0} R X).FullSubcategory :=
  (isTorsionPlus.{0,0} R X).lift (T ⋙ liftedSingle R X) (by
    intro t
    obtain ⟨m, pos, h⟩ := ann t
    exact liftedSingle_torsion R X _ m pos h)

end EndpointOrthogonality

/-- The actual constructible cut used for geometric rank has a torsion
derived diagram over the common integral group ring at all precisions. -/
def ConstructiblePhaseModel.torsionCoefficientDiagram
    {k : Type} [Field k] [Fintype k] {n : ℕ} {S : Set (Vec (Alg k) n)}
    {v : Vec (Alg k) n → Alg k} [Nontrivial (fourierComponentRing S)] [Algebra k (fourierComponentRing S)]
    (M : ConstructiblePhaseModel (k := k) S v) :=
  EndpointOrthogonality.torsionCoefficientDiagram (Integral k) _ (fourierIntegralLevelDiagram (k := k) M.phase ⋙ M.cut)
    (fun t ↦ ⟨2 ^ t.unop, pow_pos (by decide) _, coefficientAnnihilator_map M.cut
      (fourierIntegralLevelDiagram_annihilator (k := k) M.phase t.unop)⟩)

end DimensionGrowth
