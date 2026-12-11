/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveRestriction
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ConstantConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.Exactness

/-! The high-degree localization map for the compact side of weak
Lefschetz. For a projective hyperplane and any binary-power torsion
coefficient sheaf, forgetting supports on the hyperplane is surjective
above the ambient dimension and bijective one degree higher. The
coefficient can in particular be extension by zero from an affine chart.
Generic exchange and purity would identify its supported source with
the compact cohomology of the actual hyperplane slice. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MvPolynomial
open Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections Marmon
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "Ab" => AddCommGrpCat.{1}
local notation "Z₁" => AddCommGrpCat.of (ULift.{1} ℤ)
local notation "unit" Y:arg => (constantSheaf (Scheme.smallEtaleTopology Y) Ab).obj (Z₁)

variable {X Z V : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (j : V ⟶ X) [IsOpenImmersion j]
    (ranges : Set.range j.base = (Set.range i.base)ᶜ)
local notation "S" => openClosedShortComplex.{0,0} i j ranges (unit X)

def forgetHyperplaneSupports (G : Sheaf X.smallEtaleTopology Ab) (q : ℕ) :
    Ext.{1} (S).X₃ G q →+ Sheaf.H.{1} G q := (Ext.mk₀ (S).g).precomp G (zero_add q)

omit [IsClosedImmersion i] in
private theorem openTerm_vanish (G : Sheaf X.smallEtaleTopology Ab) (a n : ℕ) (ann : 2^a • 𝟙 G = 0)
    (bound : FourierAnnihilatorBound V (2^a) n) (q : ℕ) (high : n < q) :
    Subsingleton (Ext.{1} (S).X₁ G q) := by
  let R := etaleRestriction.{0,0} j
  let e := etaleRestrictionConstantSheafIso j (Z₁)
  have : Subsingleton (Sheaf.H.{1} (R.obj G) q) := bound _ (coefficientAnnihilator_map R ann) q high
  have inv := Stacks.ExtAdjunction.precomp_mk₀_bijective_of_isIso (Z := R.obj G) e.inv q
  have : Subsingleton (Ext.{1} (R.obj (unit X)) (R.obj G) q) := inv.injective.subsingleton
  let adj := extensionByZeroAdj.{0,0} j
  exact (Stacks.ExtAdjunction.extMap_bijective adj (R.obj (unit X)) G q).surjective.subsingleton

/-- Localization gives an actual surjection from the supported Yoneda
group, and injectivity when the preceding open cohomology also vanishes. -/
theorem forgetSupports_of_affineBound (G : Sheaf X.smallEtaleTopology Ab) (a n : ℕ) (ann : 2^a • 𝟙 G = 0)
    (bound : FourierAnnihilatorBound V (2^a) n) (q : ℕ) (high : n < q) :
    Function.Surjective (forgetHyperplaneSupports i j ranges G q) ∧
    (n+1 < q → Function.Injective (forgetHyperplaneSupports i j ranges G q)) := by
  let hS := openClosedShortComplex_shortExact.{0,0} i j ranges (unit X)
  have van := openTerm_vanish i j ranges G a n ann bound q high
  refine ⟨fun x ↦ Ext.contravariant_sequence_exact₂ hS G x (van.elim _ 0), ?_⟩
  intro h
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₃ hS G x hx (n₀ := q-1) (by omega)
  have prev := openTerm_vanish i j ranges G a n ann bound (q-1) (by omega)
  rw [← hw, prev.elim w 0, Ext.comp_zero]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- One projective hyperplane over a separably closed field of odd
characteristic, with an arbitrary coefficient sheaf killed by a power of two. -/
theorem projectiveHyperplane_forgetSupports {k : Type} [Field k] [IsSepClosed k] [NeZero (2 : k)]
    {n : ℕ} (l : Poly k (n+1)) (lin : l.IsHomogeneous 1)
    (G : Sheaf (AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (n+1)) k)).smallEtaleTopology Ab)
    (a : ℕ) (ann : 2^a • 𝟙 G = 0) (q : ℕ) (high : n < q) :
    let fs := fun _ : Fin 1 ↦ l
    let hom := fun _ : Fin 1 ↦ lin
    let i := fibreInclusion fs (fun _ ↦ 1) hom
    let j := (projectiveComplement fs).ι
    let m := forgetHyperplaneSupports i j (projectiveComplement_range fs _ hom) G q
    Function.Surjective m ∧ (n+1 < q → Function.Injective m) := by
  let fs := fun _ : Fin 1 ↦ l
  have bound : FourierAnnihilatorBound (projectiveComplement fs).toScheme (2^a) n :=
    projectiveComplement_binaryVanishing (r := 0) fs (fun _ ↦ 0) (fun _ ↦ lin) a
  exact forgetSupports_of_affineBound _ _ _ G a n ann bound q high

end DimensionGrowth.BettiPhaseGraph
