/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightBertiniSystemBaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFieldBaseChangeDivisor

/-! Identify a section chosen on a geometric component by its finite
subfield coordinates with the inverse image of the arithmetic divisor. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Bertini
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable (D : FamilyDivisors.{0,0}) (K Ω : Type) [Field K] [Field Ω]
  [Algebra D.k Ω] [Algebra D.k K] [Algebra K Ω] [IsScalarTower D.k K Ω]

private def sameFieldProjectionIso :
    (D.baseChangeFamily Ω).baseChange (D.baseChangeFamily Ω).k ≅ D.baseChange Ω := by
  let A := D.baseChangeFamily Ω
  have : IsIso (A.baseChangeToX A.k) := A.isIso_baseChangeToX A.k Function.bijective_id
  exact asIso (A.baseChangeToX A.k)

/-- The natural projection from the geometric fibre product to the
finite-field fibre product of a family of divisors. -/
def bertiniFieldProjection : D.baseChange Ω ⟶ D.baseChange K :=
  (sameFieldProjectionIso D Ω).inv ≫ D.baseChangeComparison Ω K Ω

theorem bertiniFieldProjection_comp : bertiniFieldProjection D K Ω ≫ D.baseChangeToX K = D.baseChangeToX Ω := by
  rw [bertiniFieldProjection,Category.assoc,D.baseChangeComparison_comp_baseChangeToX]
  change (sameFieldProjectionIso D Ω).inv ≫ (sameFieldProjectionIso D Ω).hom ≫ _ = _
  simp

theorem bertiniFieldProjection_integralFlat [Algebra.IsAlgebraic K Ω] :
    IsIntegralHom (bertiniFieldProjection D K Ω) ∧ Flat (bertiniFieldProjection D K Ω) := by
  let b := Spec.algebraMap K Ω
  let sq := D.isPullback_baseChangeComparison Ω K Ω
  have hb : IsIntegralHom b := IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have hflat : Flat b := (HasRingHomProperty.Spec_iff (P:=@Flat)).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : IsIntegralHom (D.baseChangeComparison Ω K Ω) := MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip hb
  have : Flat (D.baseChangeComparison Ω K Ω) := MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip hflat
  unfold bertiniFieldProjection
  exact ⟨inferInstance,inferInstance⟩

/-- In the extended basis, the support of the geometric linear combination
is precisely the inverse image of the corresponding finite-field member. -/
theorem bertiniFieldProjection_divisorSet (a : Fin (Module.finrank D.k D.V) → K) :
    let A := D.baseChangeFamily Ω
    A.divisorSet (∑ i, (show A.k from algebraMap K Ω (a (finCongr (D.finrank_baseChangeFamily Ω) i))) • A.basis i) =
      bertiniFieldProjection D K Ω ⁻¹' (D.specializedDivisor K a).supportSet := by
  let A := D.baseChangeFamily Ω
  let c : Fin (Module.finrank A.k A.V) → A.k := fun i ↦ algebraMap K Ω (a (finCongr (D.finrank_baseChangeFamily Ω) i))
  let e := sameFieldProjectionIso D Ω
  have eq := D.specializedDivisor_baseChangeFamily_eq_comap Ω K Ω a c (fun _ ↦ rfl)
  rw [show (D.baseChangeFamily Ω).specializedDivisor Ω c = A.specializedDivisor A.k c from rfl,
    A.specializedDivisor_self_eq_comap] at eq
  have div : A.divisor (∑ i, c i • A.basis i) =
      (D.specializedDivisor K a).comap (bertiniFieldProjection D K Ω) := by
    have lg := congrArg (fun I ↦ I.comap e.inv) eq
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp] at lg
    change (A.divisor _).comap (e.inv ≫ e.hom) = _ at lg
    simpa only [bertiniFieldProjection,e,Iso.inv_hom_id,Scheme.IdealSheafData.comap_id] using lg
  ext z
  change z ∈ (A.divisor _).supportSet ↔ _
  rw [div]
  simp only [Scheme.IdealSheafData.mem_supportSet_iff_mem_support,Scheme.IdealSheafData.support_comap]
  rfl

end DimensionGrowth
