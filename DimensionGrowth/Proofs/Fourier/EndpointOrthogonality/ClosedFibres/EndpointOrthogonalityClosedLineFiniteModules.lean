/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineCompactConstants
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineLineConstantFrobenius
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! Compact cohomology of the closed standard line with arbitrary finite
coefficients of invertible exponent. The integral constant coefficient functor
respects the cyclic decomposition, including modules that are not free. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
local notation "Mod" => ModuleCat.{0} ℤ
local notation "D" => forget₂ Mod Ab
local notation "e" => (D).asEquivalence
variable (K : Type) [Field K] [IsAlgClosed K]
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local notation "U" => Spec (.of (Polynomial K))
local notation "j" => parameterLineChart K
local notation "T" => standardLineProjectiveCompactification K
local notation "C" R:arg => constantSheaf (P).smallEtaleTopology R
local notation "res" => (openSite (j)).sheafPushforwardContinuous Mod (U).smallEtaleTopology (P).smallEtaleTopology

private def compactCyclicComparison (m d : ℕ) (pos : 0 < m) (unit : (m : K) ≠ 0) :
    ((constantCompacts (j) ℤ d).obj (ModuleCat.of ℤ (ZMod m))) ≃+ affineLineTateGroup K m d := by
  let N := ModuleCat.of ℤ (ZMod m)
  let F := sheafCompose (P).smallEtaleTopology (e).inverse
  let a := (C Mod).mapIso ((e).unitIso.app N) ≪≫
    ((constantCommuteCompose (P).smallEtaleTopology (e).inverse).app ((D).obj N)).symm ≪≫
    F.mapIso (cyclicTateSheafIso (lineBase K) m pos unit)
  let b := constantOpenRestriction (j) N ≪≫ (res).mapIso a
  exact ((extensionByZero (j) ℤ ⋙ sheafCompose (P).smallEtaleTopology (D) ⋙
    Sheaf.functorH.{0} (P).smallEtaleTopology d).mapIso b).addCommGroupIsoToAddEquiv

private theorem cyclicOff (m d : ℕ) (pos : 0 < m) (unit : (m : K) ≠ 0) (off : d ≠ 2) :
    Subsingleton ((constantCompacts (j) ℤ d).obj (ModuleCat.of ℤ (ZMod m))) := by
  have van : Subsingleton (affineLineTateGroup K m d) := by
    rcases d with _ | _ | _ | n
    · exact (affineLineTate_zeroOne K m pos unit).1
    · exact (affineLineTate_zeroOne K m pos unit).2
    · contradiction
    · exact affineLineTate_higher K m pos unit n
  exact (compactCyclicComparison K m d pos unit).injective.subsingleton

private def cyclicTop (m : ℕ) (pos : 0 < m) (unit : (m : K) ≠ 0) :
    ((constantCompacts (j) ℤ 2).obj (ModuleCat.of ℤ (ZMod m))) ≃+ ZMod m :=
  (compactCyclicComparison K m 2 pos unit).trans (affineLineTateTrace K m pos unit)

variable (m : ℕ) (unit : (m : K) ≠ 0) (N : ModuleCat.{0} (ZMod m)) [Finite N]
local notation "W" => (ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod m))).obj N

include unit in
omit [IsAlgClosed K] in
private theorem finiteCoordinates : ∃ (I : Type) (_ : Fintype I) (s : I → ℕ),
    (∀ i, 0 < s i) ∧ (∀ i, (s i : K) ≠ 0) ∧ Nonempty ((W) ≃+ (∀ i, ZMod (s i))) := by
  classical
  obtain ⟨I, hI, s, pos, ⟨a⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' N
  let f := a.trans (DirectSum.addEquivProd _)
  refine ⟨I, hI, s, fun i ↦ (pos i).trans' Nat.zero_lt_one, ?_, ⟨f⟩⟩
  intro i
  have annih (x : N) : m • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.natCast_self, zero_smul]
  let v : ∀ i, ZMod (s i) := Pi.single i 1
  have h := congrArg (fun x ↦ f x i) (annih (f.symm v))
  have d : s i ∣ m := (ZMod.natCast_eq_zero_iff m (s i)).mp (by
    simpa [v, Nat.smul_one_eq_cast] using h)
  obtain ⟨r,hr⟩ := d
  intro hz
  apply unit
  rw [hr,Nat.cast_mul,hz,zero_mul]

private def modularCompactCoordinates {I : Type} [Fintype I] (s : I → ℕ)
    (f : (W) ≃+ (∀ i, ZMod (s i))) (d : ℕ) :
    ((constantCompacts (j) (ZMod m) d).obj N) ≃+
      (∀ i, (constantCompacts (j) ℤ d).obj (ModuleCat.of ℤ (ZMod (s i)))) := by
  let F := constantCompacts (j) ℤ d
  letI : (extensionByZero (j) ℤ).IsLeftAdjoint := (extensionByZeroAdjunction (j)).isLeftAdjoint
  letI : PreservesBinaryBiproducts (extensionByZero (j) ℤ) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  letI : (extensionByZero (j) ℤ).Additive := Functor.additive_of_preservesBinaryBiproducts _
  letI : F.Additive := inferInstanceAs (constantCompacts (j) ℤ d).Additive
  let v (i : I) := ModuleCat.of ℤ (ZMod (s i))
  let l : (W) ≅ ModuleCat.of ℤ (∀ i, v i) := f.toIntLinearEquiv.toModuleIso
  exact (constantCompactRestriction (j) (Int.castRingHom (ZMod m)) N d ≪≫ F.mapIso l ≪≫
    cohomologyProduct F v).addCommGroupIsoToAddEquiv

private def compareChart (a : U ⟶ P) [IsOpenImmersion a] (h : a = (j)) (d : ℕ) :
    ((constantCompacts a (ZMod m) d).obj N) ≃+ ((constantCompacts (j) (ZMod m) d).obj N) := by
  subst a
  rfl

include unit in
/-- The actual compact groups of a finite module over any invertible residue
ring are concentrated in degree two. -/
theorem closedLineFiniteModule_compact_off (d : ℕ) (off : d ≠ 2) :
    Subsingleton ((constantCompacts (T).j (ZMod m) d).obj N) := by
  obtain ⟨I, hI, s, pos, hu, ⟨f⟩⟩ := finiteCoordinates K m unit N
  have (i : I) := cyclicOff K (s i) d (pos i) (hu i) off
  exact ((compareChart K m N _ (standardLineProjective_chart K) d).trans
    (modularCompactCoordinates K m N s f d)).injective.subsingleton

/-- A choice of cyclic factors and geometric roots identifies the top group
with the original finite module as an additive group. -/
@[no_expose] def closedLineFiniteModule_compact_top :
    ((constantCompacts (T).j (ZMod m) 2).obj N) ≃+ N := by
  apply (compareChart K m N _ (standardLineProjective_chart K) 2).trans
  apply Classical.choice
  obtain ⟨I, hI, s, pos, hu, ⟨f⟩⟩ := finiteCoordinates K m unit N
  exact ⟨(modularCompactCoordinates K m N s f 2).trans
    ((AddEquiv.piCongrRight fun i ↦ cyclicTop K (s i) (pos i) (hu i)).trans f.symm)⟩

end DimensionGrowth.EndpointOrthogonality
