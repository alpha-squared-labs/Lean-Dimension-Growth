/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierBoundaryCoordinates
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ParameterProjectiveLineCompactDegree
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramComparison
import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactConstantCoefficients
import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactDegreeZero
import Mathlib.Algebra.Module.ZMod

/-! The constant binary local system on a geometric projective line
with any finite set of punctures. Boundary coordinates and the Kummer
degree trace compute its actual compact Euler characteristic. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]
abbrev binaryProjectiveLine := AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local notation "Λ" => ZMod 2
local instance : IsIntegral (binaryProjectiveLine K) := lineIntegral K
variable {U : Scheme.{0}} (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
abbrev punctures := {x : binaryProjectiveLine K // x ∉ Set.range j}
abbrev binaryCompactGroup (d : ℕ) := (fourierCompactModuleFunctor j Λ d).obj (constantModTwoModule U)

private def binaryLinearEquiv {V W : Type*} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]
    (e : V ≃+ W) : V ≃ₗ[Λ] W := { e with map_smul' := ZMod.map_smul e.toAddMonoidHom }

abbrev constantCompactGroup {X Y : Scheme.{0}} (u : X ⟶ Y) [IsOpenImmersion u]
    {S : Type} [Field S] (N : ModuleCat.{0} S) (d : ℕ) :=
  (fourierCompactModuleFunctor u S d).obj ((constantSheaf X.smallEtaleTopology _).obj N)

/-- Compact ranks for a constant local system over any finite binary
extension are its rank times the compact ranks over the prime field. -/
theorem constantCompact_rank {X Y : Scheme.{0}} (u : X ⟶ Y) [IsOpenImmersion u]
    (S : Type) [Field S] [Finite S] [CharP S 2] (N : ModuleCat.{0} S) [Module.Finite S N] (d : ℕ) :
    finrank S (constantCompactGroup u N d) = finrank S N *
      finrank Λ (constantCompactGroup u (ModuleCat.of Λ Λ) d) := by
  let : Algebra Λ S := ZMod.algebra _ _
  let := Module.restrictScalars Λ S N
  let := IsScalarTower.restrictScalars Λ S N
  let := Module.restrictScalars Λ S (constantCompactGroup u N d)
  let := IsScalarTower.restrictScalars Λ S (constantCompactGroup u N d)
  let M := (ModuleCat.restrictScalars (algebraMap Λ S)).obj N
  let : Module.Finite Λ M := Module.Finite.trans (R := Λ) (A := S) (M := N)
  let F := constantCompacts u Λ d
  let v (_ : Fin (finrank Λ M)) := ModuleCat.of Λ Λ
  let : (extensionByZero u Λ).IsLeftAdjoint := (extensionByZeroAdjunction u).isLeftAdjoint
  let : PreservesBinaryBiproducts (extensionByZero u Λ) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  let : (extensionByZero u Λ).Additive := Functor.additive_of_preservesBinaryBiproducts _
  let : F.Additive := inferInstanceAs (constantCompacts u Λ d).Additive
  let e := constantCompactRestriction u (algebraMap Λ S) N d ≪≫
    F.mapIso (finBasis Λ M).equivFun.toModuleIso ≪≫ cohomologyProduct F v
  have h := (binaryLinearEquiv (V := constantCompactGroup u N d)
    (W := Fin (finrank Λ M) → constantCompactGroup u (ModuleCat.of Λ Λ) d)
    e.addCommGroupIsoToAddEquiv).finrank_eq
  apply Nat.eq_of_mul_eq_mul_left (finrank_pos (R := Λ) (M := S))
  rw [← mul_assoc,finrank_mul_finrank Λ S N,finrank_mul_finrank Λ S (constantCompactGroup u N d),h]
  simp only [Module.finrank,rank_fun_eq_lift_mul,Fintype.card_fin,Cardinal.toNat_mul,
    Cardinal.toNat_natCast,Cardinal.toNat_lift]
  rfl

private def constantH0 {X : Scheme.{0}} [IrreducibleSpace X] : Sheaf.H.{0} (constantModTwoAbelian X) 0 ≃+ Λ := by
  let s := geometricPoint (Classical.choice (inferInstance : Nonempty X))
  apply AddEquiv.symm
  refine AddEquiv.ofBijective (binaryGlobalConstant X) ⟨?_,binaryGlobalConstant_surjective X⟩
  intro v w eq
  rw [← binaryGlobalConstant_germ s v,eq,binaryGlobalConstant_germ]

set_option maxHeartbeats 650000 in
private def fullLineCohomology (full : ∀ x : binaryProjectiveLine K, x ∈ Set.range j) (d : ℕ) :
    compactCohomology j (constantModTwoModule U) d ≃+ Sheaf.H.{0} (constantModTwoAbelian (binaryProjectiveLine K)) d := by
  let L := compactConstantLocalization j (ModuleCat.of Λ Λ)
  have hz : IsZero L.X₃ := by
    apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' (binaryProjectiveLine K)).jointlyReflectIsomorphisms AddCommGrpCat.{0}).isZero_iff.mpr
    rintro ⟨_,⟨x⟩⟩
    exact compactConstantLocalization_zero_on_open j (geometricPoint x) (ModuleCat.of Λ Λ) (full _)
  have : IsIso L.f := (compactConstantLocalization_shortExact j (ModuleCat.of Λ Λ)).isIso_f_iff.mpr hz
  exact ((Sheaf.functorH.{0} _ d).mapIso (asIso L.f)).addCommGroupIsoToAddEquiv

/-- Finite-coefficient Euler–Poincaré for the constant sheaf on the
original open of the geometric line, including the empty puncture set. -/
theorem constantBinaryCurveEuler [Nonempty U] [PreirreducibleSpace U] [Finite (punctures K j)] :
    (finrank Λ (binaryCompactGroup K j 0) : ℤ) - finrank Λ (binaryCompactGroup K j 1) + finrank Λ (binaryCompactGroup K j 2) = 2 - Nat.card (punctures K j) := by
  classical
  have two : finrank Λ (binaryCompactGroup K j 2) = 1 :=
    (binaryLinearEquiv (V := binaryCompactGroup K j 2) (compactDegree K j)).finrank_eq.trans (finrank_self Λ)
  by_cases h : Nonempty (punctures K j)
  · let b := h.some
    let I := {x : (punctures K j) // x ≠ b}
    let idx : Option I ≃ (punctures K j) := Equiv.optionSubtypeNe b
    let := Fintype.ofFinite I
    have : Subsingleton (binaryCompactGroup K j 0) := compactDegreeZero j
      ⟨b.val,j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j b.val,b.property⟩
        (constantModTwoModule U) («P» := fun _ ↦ True) (Sheaf.isLocallyConstantIn_constantSheaf trivial)
    have first : finrank Λ (binaryCompactGroup K j 1) = Fintype.card I := by
      rw [(binaryLinearEquiv (V := binaryCompactGroup K j 1) (projectiveLine_compactFirst_coordinates K j idx)).finrank_eq]
      simp
    rw [finrank_zero_of_subsingleton,first,two,← Nat.card_congr idx,Finite.card_option,Nat.card_eq_fintype_card]
    omega
  · have full (x : binaryProjectiveLine K) : x ∈ Set.range j := by_contra fun hx ↦ h ⟨⟨x,hx⟩⟩
    have zeroth := binaryLinearEquiv (V := binaryCompactGroup K j 0) ((fullLineCohomology K j full 0).trans constantH0)
    have : Subsingleton (binaryCompactGroup K j 1) := by
      let := projectiveLine_modTwoFirst_zero K
      exact (fullLineCohomology K j full 1).injective.subsingleton
    have : IsEmpty (punctures K j) := not_nonempty_iff.mp h
    have first : finrank Λ (binaryCompactGroup K j 1) = 0 := finrank_zero_of_subsingleton
    rw [zeroth.finrank_eq,finrank_self,first,two,Nat.card_of_isEmpty]
    norm_num

/-- The three compact groups of the constant binary sheaf are finite,
including degree one when the set of punctures is empty. -/
theorem constantBinaryCurve_finite [Nonempty U] [PreirreducibleSpace U] [Finite (punctures K j)]
    (i : ℕ) (hi : i ≤ 2) : Finite (binaryCompactGroup K j i) := by
  classical
  by_cases h : Nonempty (punctures K j)
  · let b := h.some
    let I := {x : punctures K j // x ≠ b}
    interval_cases i
    · have : Subsingleton (binaryCompactGroup K j 0) := compactDegreeZero j
        ⟨b.val, j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j b.val, b.property⟩
        (constantModTwoModule U) («P» := fun _ ↦ True) (Sheaf.isLocallyConstantIn_constantSheaf trivial)
      infer_instance
    · exact Finite.of_injective _ (projectiveLine_compactFirst_coordinates K j (Equiv.optionSubtypeNe b)).injective
    · exact Finite.of_injective _ (compactDegree K j).injective
  · have full (x : binaryProjectiveLine K) : x ∈ Set.range j := by_contra fun hx ↦ h ⟨⟨x,hx⟩⟩
    interval_cases i
    · exact Finite.of_injective _ ((fullLineCohomology K j full 0).trans constantH0).injective
    · let := projectiveLine_modTwoFirst_zero K
      exact Finite.of_injective _ (fullLineCohomology K j full 1).injective
    · exact Finite.of_injective _ (compactDegree K j).injective

/-- The finite-coefficient curve formula on a punctured geometric line
for every constant local system over a finite field of characteristic two. -/
theorem constantCurveEuler [Nonempty U] [PreirreducibleSpace U] [Finite (punctures K j)]
    (S : Type) [Field S] [Finite S] [CharP S 2] (N : ModuleCat.{0} S) [Module.Finite S N] :
    (finrank S (constantCompactGroup j N 0) : ℤ) - finrank S (constantCompactGroup j N 1) +
      finrank S (constantCompactGroup j N 2) = (finrank S N : ℤ) * (2 - Nat.card (punctures K j)) := by
  rw [constantCompact_rank j S N 0,constantCompact_rank j S N 1,constantCompact_rank j S N 2]
  push_cast
  rw [← mul_sub,← mul_add,← constantBinaryCurveEuler K j]

end DimensionGrowth.Fourier
