/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierConstantCurve
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleStacksExtensionByZero
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.DescentSheafExactness
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.GaloisTrivializationExists
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.MonodromyEquivalence
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.NormalFibre
import Mathlib.FieldTheory.Finiteness
import Mathlib.RepresentationTheory.Basic

/-! Trivial geometric monodromy identifies a locally constant sheaf with
the constant sheaf in its original coefficient universe. This applies to
binary rank-one systems on punctured geometric projective lines. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Opposite
namespace DimensionGrowth.Fourier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every automorphism of a module of rank at most one over a field
with two elements fixes every vector. -/
theorem binaryLineAction_eq_one {S G V : Type*} [Field S] [Finite S] [Group G]
    [AddCommGroup V] [Module S V] [Module.Finite S V] (two : Nat.card S = 2)
    (rank : finrank S V ≤ 1) (ρ : Representation S G V) (g : G) : ρ g = 1 := by
  classical
  let := Fintype.ofFinite S
  have : Finite V := Finite.of_injective (finBasis S V).equivFun (LinearEquiv.injective _)
  let := Fintype.ofFinite V
  have cap : Fintype.card V ≤ 2 := by
    rw [Module.card_eq_pow_finrank (K := S), ← Nat.card_eq_fintype_card, two]
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) rank
  apply LinearMap.ext
  intro x
  change ρ g x = x
  by_cases zero : x = 0
  · simp [zero]
  have nz : ρ g x ≠ 0 := by
    intro h
    have back := congrArg (ρ g⁻¹) h
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel,
      map_one, map_zero] at back
    exact zero back
  by_contra diff
  have three := Finset.card_le_univ ({0, x, ρ g x} : Finset V)
  simp [Ne.symm zero, Ne.symm nz, Ne.symm diff] at three
  omega

variable {S : Type} [Field S] {X : Scheme.{0}} [IrreducibleSpace X]
local instance smallResidualLimits : HasLimitsOfSize.{0,0} (ModuleCat.{1} S) := hasLimitsOfSizeOfUnivLE _
local notation "L" => ModuleCat.uliftFunctor.{1,0} S
local notation "J" => X.smallEtaleTopology
local notation "B" => ModuleCat.{1} S
/-- The residual module sheaf in the coefficient universe of geometric monodromy. -/
abbrev liftedResidualSystem (F : Sheaf (J) (ModuleCat.{0} S)) : Sheaf (J) (B) :=
  (sheafCompose (J) (L)).obj F

/-- Rank of the monodromy module at a chosen geometric point. -/
abbrev residualMonodromyRank (x : GeometricPoint X) (F : Sheaf (J) (B)) : ℕ :=
  finrank S ((monodromyAction (C := B) x).obj F.obj).V

/-- A trivial action on the geometric monodromy module descends to a
constant sheaf of the same rank on the original scheme. -/
theorem localSystem_constant_of_trivialMonodromy (hX : IsGeometricallyUnibranch X)
    (x : GeometricPoint X) (F : Sheaf (J) (B)) (lisse : ftlcProperty X S F)
    (N : ModuleCat.{1} S) [Module.Finite S N] (rank : residualMonodromyRank x F = finrank S N)
    (trivial : ∀ σ, ((monodromyAction x).obj F.obj).ρ σ = 1) :
    Nonempty (F ≅ (constantSheaf (J) (B)).obj N) := by
  obtain ⟨A,M,hM,⟨e⟩⟩ := trivializedByPointedGaloisCovers hX x S F lisse
  let G := A.etaleGaloisCovering hX
  let P := F.obj.obj (op G.cover)
  let : Module.Finite S P := Module.Finite.equiv (e.sectionsEquiv hX)
  have hP : finrank S P = finrank S N := (e.monodromyEquiv hX).finrank_eq.trans rank
  let E : P ≃ₗ[S] N := (finBasis S P).equivFun.trans <|
    (LinearEquiv.funCongrLeft S S (finCongr hP.symm)).trans (finBasis S N).equivFun.symm
  obtain ⟨α⟩ := G.nonempty_iso_descentSheaf e
  have fixed (τ : Aut A.obj) : G.sectionsRepresentation F τ = 1 := by
    ext v
    obtain ⟨σ, hσ⟩ := surjective_galoisAut A τ⁻¹
    have eq : (((monodromyAction x).obj F.obj).ρ σ).asHom.hom (e.monodromyEquiv hX v) =
        e.monodromyEquiv hX (F.obj.map ((finiteEtaleToEtale X).map (galoisAutHom x σ A)).op v) :=
      monodromyAction_ρ_ι_apply F.obj σ (op A) v
    apply (e.monodromyEquiv hX).injective
    change e.monodromyEquiv hX (F.obj.map (G.actHom τ⁻¹).op v) = e.monodromyEquiv hX v
    rw [← hσ]
    rw [trivial σ] at eq
    exact eq.symm
  obtain ⟨β⟩ := G.nonempty_descentSheaf_iso_constantSheaf P (G.sectionsRepresentation F) fixed
  exact ⟨α ≪≫ β ≪≫ (constantSheaf (J) (B)).mapIso E.toModuleIso⟩

/-- Descend the constant-sheaf isomorphism to the coefficient universe
where the compact cohomology of the given sheaf is computed. -/
theorem smallSystem_constant_of_trivialMonodromy (hX : IsGeometricallyUnibranch X)
    (x : GeometricPoint X) (F : Sheaf (J) (ModuleCat.{0} S)) (lisse : ftlcProperty X S (liftedResidualSystem F))
    (N : ModuleCat.{0} S) [Module.Finite S N] (rank : residualMonodromyRank x (liftedResidualSystem F) = finrank S N)
    (trivial : ∀ σ, ((monodromyAction x).obj (liftedResidualSystem F).obj).ρ σ = 1) :
    Nonempty (F ≅ (constantSheaf (J) (ModuleCat.{0} S)).obj N) := by
  have : (J).PreservesSheafification (L) := EtaleSiteComparison.smallEtaleModuleLiftPreservesSheafification S X
  let e : (L).obj N ≃ₗ[S] N := ULift.moduleEquiv
  let : Module.Finite S ((L).obj N) := Module.Finite.equiv e.symm
  obtain ⟨iso⟩ := localSystem_constant_of_trivialMonodromy hX x _ lisse ((L).obj N) (rank.trans e.finrank_eq.symm) trivial
  exact ⟨(fullyFaithfulSheafCompose (J) (ModuleCat.fullyFaithfulUliftFunctor.{0,0,1} S)).preimageIso
    (iso ≪≫ ((constantCommuteCompose (J) (L)).app N).symm)⟩

/-- A finite type locally constant sheaf on a geometrically unibranch
irreducible scheme with binary rank-one monodromy is the constant sheaf. -/
theorem binaryLine_localSystem_constant [Finite S] (two : Nat.card S = 2) (hX : IsGeometricallyUnibranch X)
    (x : GeometricPoint X) (F : Sheaf (J) (B)) (lisse : ftlcProperty X S F)
    (N : ModuleCat.{1} S) [Module.Finite S N]
    (rank : finrank S ((monodromyAction (C := B) x).obj F.obj).V = finrank S N) (line : finrank S N ≤ 1) :
    Nonempty (F ≅ (constantSheaf (J) (B)).obj N) := by
  obtain ⟨A,M,hM,⟨e⟩⟩ := trivializedByPointedGaloisCovers hX x S F lisse
  let : Module.Finite S ((monodromyAction x).obj F.obj).V := e.finite_monodromy hX
  apply localSystem_constant_of_trivialMonodromy hX x F lisse N rank
  intro σ
  apply (ModuleCat.endRingEquiv _).injective
  exact binaryLineAction_eq_one two (rank.le.trans line) (actionLinearRepr ((monodromyAction x).obj F.obj)) σ

/-- The same comparison before raising the coefficient universe,
where the original compact cohomology functor is defined. -/
theorem binaryLine_smallSystem_constant [Finite S] (two : Nat.card S = 2) (hX : IsGeometricallyUnibranch X)
    (x : GeometricPoint X) (F : Sheaf (J) (ModuleCat.{0} S)) (lisse : ftlcProperty X S (liftedResidualSystem F))
    (N : ModuleCat.{0} S) [Module.Finite S N]
    (rank : residualMonodromyRank x (liftedResidualSystem F) = finrank S N) (line : finrank S N ≤ 1) :
    Nonempty (F ≅ (constantSheaf (J) (ModuleCat.{0} S)).obj N) := by
  let F' := liftedResidualSystem F
  obtain ⟨A,M,hM,⟨e⟩⟩ := trivializedByPointedGaloisCovers hX x S F' lisse
  let : Module.Finite S ((monodromyAction x).obj F'.obj).V := e.finite_monodromy hX
  apply smallSystem_constant_of_trivialMonodromy hX x F lisse N rank
  intro σ
  apply (ModuleCat.endRingEquiv _).injective
  exact binaryLineAction_eq_one two (rank.le.trans line) (actionLinearRepr ((monodromyAction x).obj F'.obj)) σ

/-- Every open subscheme of the geometric projective line is geometrically unibranch. -/
theorem puncturedLine_unibranch (K : Type) [Field K] {U : Scheme.{0}}
    (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j] : IsGeometricallyUnibranch U := by
  have : IsNormal (Spec (.of K)) := isNormal_spec_of_isIntegrallyClosed K
  have : SmoothOfRelativeDimension 1 (EtaleCompactSections.ParameterProjectiveLine.lineBase K) :=
    EtaleCompactSections.ParameterProjectiveLine.lineSmooth K
  have : Smooth (EtaleCompactSections.ParameterProjectiveLine.lineBase K) := SmoothOfRelativeDimension.smooth 1 _
  have : IsNormal (binaryProjectiveLine K) :=
    isNormal_of_smooth (EtaleCompactSections.ParameterProjectiveLine.lineBase K)
  have : IsNormal U := isNormal_of_isOpenImmersion j
  exact isGeometricallyUnibranch_of_isNormal

/-- Compact Euler characteristic of the given locally constant residual sheaf
on the punctured projective line when its monodromy rank is at most one. -/
theorem binaryLineCurveEuler [Finite S] (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {U : Scheme.{0}} (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
    [IrreducibleSpace U] [Finite (punctures K j)] [CharP S 2]
    (two : Nat.card S = 2) (x : GeometricPoint U) (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (lisse : ftlcProperty U S (liftedResidualSystem F)) (N : ModuleCat.{0} S) [Module.Finite S N]
    (rank : residualMonodromyRank x (liftedResidualSystem F) = finrank S N) (line : finrank S N ≤ 1) :
    (finrank S ((fourierCompactModuleFunctor j S 0).obj F) : ℤ) -
      finrank S ((fourierCompactModuleFunctor j S 1).obj F) +
      finrank S ((fourierCompactModuleFunctor j S 2).obj F) =
      (finrank S N : ℤ) * (2 - Nat.card (punctures K j)) := by
  obtain ⟨e⟩ := binaryLine_smallSystem_constant two (puncturedLine_unibranch K j) x F lisse N rank line
  have eq (d : ℕ) : finrank S ((fourierCompactModuleFunctor j S d).obj F) =
      finrank S (constantCompactGroup j N d) :=
    ((fourierCompactModuleFunctor j S d).mapIso e).toLinearEquiv.finrank_eq
  rw [eq, eq, eq, constantCurveEuler K j S N]

end DimensionGrowth.Fourier
