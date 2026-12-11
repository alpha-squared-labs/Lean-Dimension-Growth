/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactCoverEuler
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierConstantCurve

/-! The finite pushforward of the constant sheaf on a connected cover
of a punctured line has compact Euler characteristic given by the actual
different and ramification indices of its smooth compactification. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Curves Stacks.EtaleCohomology Module
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleBaseChange EllipticArtinSchreier Stacks.AlgebraicGeometry.ProjPolyChart CurveRamification
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K S : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] [Field S] [Finite S] [CharP S 2]
local notation "M" => ModuleCat.{0} S
local notation "L" X:arg => (constantSheaf (Scheme.smallEtaleTopology X) M).obj (ModuleCat.of S S)
variable {U : Scheme.{0}} [IrreducibleSpace U] (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
    (V : U.Etale) [IsFinite V.hom] [conn : ConnectedSpace V.left]
    (C : CoverCompactification K (projToSpecCoeff K 1) j V.hom)
local instance : ConnectedSpace ((𝟭 Scheme).obj V.left) := conn
local notation "P" => (coverDirectImage M V).obj ((L U).over V)
local notation "H" i:arg => (fourierCompactModuleFunctor j S i).obj (P)
local notation "d" => CoverCompactification.coverDegree j V.hom C
local notation "r" => Nat.card (punctures K j)

private theorem finrank_of_addEquiv {A B : Type} [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
    (e : A ≃+ B) : finrank S A = finrank S B := by
  let : Algebra (ZMod 2) S := ZMod.algebra _ _
  let := Module.restrictScalars (ZMod 2) S A
  let := IsScalarTower.restrictScalars (ZMod 2) S A
  let := Module.restrictScalars (ZMod 2) S B
  let := IsScalarTower.restrictScalars (ZMod 2) S B
  apply Nat.eq_of_mul_eq_mul_left (finrank_pos (R:=ZMod 2) («M»:=S))
  rw [finrank_mul_finrank,finrank_mul_finrank]
  exact (binaryLinearEquiv e).finrank_eq

omit [IsAlgClosed K] [NeZero (2:K)] [IrreducibleSpace U] [IsFinite V.hom] conn in
include C in
/-- Compact Shapiro on the finite morphism extending the given étale cover. -/
theorem CoverCompactification.permutationCompactRank (i : ℕ) :
    finrank S (H i) = finrank S (constantCompactGroup C.j (ModuleCat.of S S) i) := by
  let F := fourierCompactModuleFunctor j S i
  let cmp := (sheafCompose (binaryProjectiveLine K).smallEtaleTopology (forget₂ M AddCommGrpCat.{0})).mapIso
    (properDirectImageExtensionByZeroIso C.isPullback.flip (L V.left))
  let a := ((Sheaf.functorH.{0} _ i).mapIso cmp).addCommGroupIsoToAddEquiv.trans
    (finiteDirectImageCohomology C.fb (finite_coverLiftNeighborhoods C.fb) (compactAbelianSheaf C.j (L V.left)) i)
  exact (F.mapIso (geometricConstantDirectImageIso V S)).toLinearEquiv.finrank_eq.trans (finrank_of_addEquiv (S:=S) a)

omit [IrreducibleSpace U] in
include C in
theorem CoverCompactification.permutationEuler [Finite (punctures K j)] :
    (finrank S (H 0) : ℤ) - finrank S (H 1) + finrank S (H 2) =
      (d : ℤ) * (2 - (r : ℤ)) - ∑ x ∈ C.finite_compl.toFinset,
        ((differentMultiplicity C.fb x : ℤ) + 1 - index C.fb x) := by
  have : Finite {z : C.Vb // z ∉ Set.range C.j} := C.finite_compl.to_subtype
  have : IsIntegral C.Vb := C.isCurve.toIsVariety.toIsIntegral
  have : Nonempty V.left := @ConnectedSpace.toNonempty V.left _ conn
  have : IsIntegral V.left := isIntegral_of_isOpenImmersion C.j
  have : Nonempty ((𝟭 Scheme).obj V.left) := @ConnectedSpace.toNonempty V.left _ conn
  have : PreirreducibleSpace ((𝟭 Scheme).obj V.left) := inferInstanceAs (PreirreducibleSpace V.left)
  simp only [CoverCompactification.permutationCompactRank j V C]
  rw [compactCurveEuler C.q C.j, finrank_self, Nat.cast_one,one_mul]
  exact CoverCompactification.puncturedRiemannHurwitz j V.hom C

omit [IrreducibleSpace U] in
include C in
theorem CoverCompactification.permutationEuler_tame [Finite (punctures K j)]
    (tame : ∀ x : C.Vb,x ∉ Set.range C.j → ¬ringChar ((binaryProjectiveLine K).residueField (C.fb x)) ∣ index C.fb x) :
    (finrank S (H 0) : ℤ) - finrank S (H 1) + finrank S (H 2) = (d : ℤ) * (2 - (r : ℤ)) := by
  have : Finite {z : C.Vb // z ∉ Set.range C.j} := C.finite_compl.to_subtype
  have : IsIntegral C.Vb := C.isCurve.toIsVariety.toIsIntegral
  have : Nonempty V.left := @ConnectedSpace.toNonempty V.left _ conn
  have : IsIntegral V.left := isIntegral_of_isOpenImmersion C.j
  have : Nonempty ((𝟭 Scheme).obj V.left) := @ConnectedSpace.toNonempty V.left _ conn
  have : PreirreducibleSpace ((𝟭 Scheme).obj V.left) := inferInstanceAs (PreirreducibleSpace V.left)
  simp only [CoverCompactification.permutationCompactRank j V C]
  rw [compactCurveEuler C.q C.j,finrank_self,Nat.cast_one,one_mul]
  exact CoverCompactification.puncturedRiemannHurwitz_tame j V.hom C tame

end DimensionGrowth.Fourier
