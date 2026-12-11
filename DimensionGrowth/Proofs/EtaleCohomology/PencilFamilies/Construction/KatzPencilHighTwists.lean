/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzAmbientEulerPolynomial
public import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic
import StacksFrontier.AlgebraicGeometry.ProperAmpleCohomology.Basic
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyComparison
import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafTensorUnitSmul
import StacksFrontier.AlgebraicGeometry.CoherentKernel.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneTwistSequence

/-! Comparing the Euler characteristic and the section dimension in Katz, Lemma 9. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.Ample
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))

private theorem finrank_degreeZero (F : X.Modules) :
    letI := Module.compHom Γ(F, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom
    Module.finrank k (cohomologyOverField k f F 0) = Module.finrank k Γ(F, ⊤) := by
  let h := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)
  let e := (ModuleCat.restrictScalars h.hom).mapIso
    ((_root_.SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerivedZeroIsoSelf.app F)
  have ht : h = (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop :=
    congrArg (fun a ↦ (Scheme.ΓSpecIso (.of k)).inv ≫ a) (Scheme.Hom.appLE_preimage_self f ⊤)
  let rank (a : CommRingCat.of k ⟶ Γ(X, ⊤)) :=
    letI := Module.compHom Γ(F, ⊤) a.hom
    Module.finrank k Γ(F, ⊤)
  exact e.toLinearEquiv.finrank_eq.trans (congrArg rank ht)

private theorem euler_of_vanishing [IsProper f] (F : X.Modules) [F.IsCoherent]
    (hv : ∀ i : ℕ, 0 < i → IsZero (cohomologyOverField k f F i)) :
    letI := Module.compHom Γ(F, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom
    eulerCharacteristic k f F = (Module.finrank k Γ(F, ⊤) : ℤ) := by
  rw [eulerCharacteristic_eq_finsum]
  rw [finsum_eq_single _ 0]
  · simpa using congrArg (fun n : ℕ ↦ (n : ℤ)) (finrank_degreeZero f F)
  · intro n hn
    have := ModuleCat.subsingleton_of_isZero (hv n (Nat.pos_of_ne_zero hn))
    simp [Module.finrank_zero_of_subsingleton]

/-- On any proper polarized scheme over a field, the Euler polynomial reads
the dimension of ordinary global sections in all sufficiently large degrees. -/
theorem eventually_power_euler_eq_finrank [IsProper f] (A : X.Modules) [IsInvertibleModule X A]
    (amp : IsAmple X A) : ∃ N : ℕ, ∀ j ≥ N,
      let B := tensorPowModule X A (j : ℤ)
      have := ambientPower_coherent f A (j : ℤ)
      letI := Module.compHom Γ(B, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom
      eulerCharacteristic k f B = (Module.finrank k Γ(B, ⊤) : ℤ) := by
  let O := _root_.SheafOfModules.unit X.ringCatSheaf
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : O.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.structureSheaf_isCoherent X
  obtain ⟨N, hN⟩ := Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist f O A amp
  refine ⟨N, fun j hj ↦ ?_⟩
  let B := tensorPowModule X A (j : ℤ)
  have := ambientPower_coherent f A (j : ℤ)
  apply euler_of_vanishing f B
  intro n hn
  let E := Stacks.RelativeVeryAmple.tensorModules X O B
  let e : E ≅ B := AlgebraicGeometry.SheafOfModules.sheafTensorRightUnitIso X.sheaf B
  have hz := (isZero_cohomologyOverField_iff_isZero_hgroup k f E n).mpr (hN j n hj hn)
  exact hz.of_iso (cohomologyOverFieldIso k f e n).symm

/-- The restriction of a power to a fibre proper over a field is coherent. -/
theorem restrictedPower_coherent [IsProper f] {V : Scheme.{0}} (i : X ⟶ V)
    (A : V.Modules) [IsInvertibleModule V A] (n : ℤ) :
    ((Scheme.Modules.pullback i).obj (tensorPowModule V A n)).IsCoherent := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsInvertibleModule V (tensorPowModule V A n) := isInvertibleModule_tensorPowModule V A n
  exact Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X _

/-- On a proper fibre with ample restricted polarization, the Euler
characteristic of the restricted j-th power is its section dimension for j large. -/
theorem eventually_restrictedPower_euler_eq_finrank [IsProper f] {V : Scheme.{0}} (i : X ⟶ V)
    (A : V.Modules) [IsInvertibleModule V A] (amp : IsAmple X ((Scheme.Modules.pullback i).obj A)) :
    ∃ N : ℕ, ∀ j ≥ N,
      let D := (Scheme.Modules.pullback i).obj (tensorPowModule V A (j : ℤ))
      have := restrictedPower_coherent f i A (j : ℤ)
      letI := Module.compHom Γ(D, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom
      eulerCharacteristic k f D = (Module.finrank k Γ(D, ⊤) : ℤ) := by
  let B := (Scheme.Modules.pullback i).obj A
  obtain ⟨N, hN⟩ := eventually_power_euler_eq_finrank f B amp
  refine ⟨N, fun j hj ↦ ?_⟩
  let D := (Scheme.Modules.pullback i).obj (tensorPowModule V A (j : ℤ))
  have : D.IsCoherent := restrictedPower_coherent f i A (j : ℤ)
  have := ambientPower_coherent f B (j : ℤ)
  let e : D ≅ tensorPowModule X B (j : ℤ) :=
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso i A _
  let U := _root_.SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens)) ⋙
    ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom
  exact (eulerCharacteristic_eq_of_iso k f e).trans ((hN j hj).trans
    (congrArg (fun n : ℕ ↦ (n : ℤ)) (U.mapIso e.symm).toLinearEquiv.finrank_eq))

end DimensionGrowth.Katz
