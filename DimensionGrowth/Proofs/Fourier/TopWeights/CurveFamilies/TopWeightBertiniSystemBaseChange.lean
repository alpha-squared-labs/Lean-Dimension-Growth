/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightBertiniGeometricParameters
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFieldBaseChange

/-! Transfer a marked Bertini system over the original finite field
to an algebraic closure and then to a geometric covering component,
keeping the original finite-subfield coordinates for specialization. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.Bertini
open scoped TensorProduct
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

/-- The three distinguished divisors and the common-zero codimension
hypotheses survive any algebraic extension of the field of constants. -/
def bertiniHypotheses_algebraicBaseChange (D : FamilyDivisors.{0,0}) (h : D.Hypotheses)
    (Ω : Type) [Field Ω] [Algebra D.k Ω] [Algebra.IsAlgebraic D.k Ω] : (D.baseChangeFamily Ω).Hypotheses := by
  let A := D.baseChangeFamily Ω
  let b := Spec.algebraMap D.k Ω
  let g := D.baseChangeToX Ω
  have fs : Flat b ∧ Surjective b := (flat_and_surjective_SpecMap_iff _).mpr (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have : IsIntegralHom b := IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have : Flat g := MorphismProperty.pullback_fst D.toBase b fs.1
  have : Surjective g := MorphismProperty.pullback_fst D.toBase b fs.2
  have : IsIntegralHom g := MorphismProperty.pullback_fst D.toBase b ‹IsIntegralHom b›
  have : LocallyOfFiniteType A.toBase := MorphismProperty.pullback_snd D.toBase b h.locallyOfFiniteType
  have : QuasiCompact A.toBase := MorphismProperty.pullback_snd D.toBase b h.quasiCompact
  have : GeometricallyIrreducible A.toBase := MorphismProperty.pullback_snd D.toBase b h.geometricallyIrreducible
  apply bertiniHypotheses_of_integralFlatPullback D A h g (fun v ↦ (1 : Ω) ⊗ₜ[D.k] v)
  intro v
  have div : A.divisor ((1 : Ω) ⊗ₜ[D.k] v) = (D.divisor v).comap g := by
    change Stacks.Divisors.zeroScheme (D.baseChange Ω) (D.baseChangeModule Ω)
      ((D.baseChangeFamily Ω).sectionOf ((1 : Ω) ⊗ₜ[D.k] v)) = _
    rw [D.sectionOf_baseChangeFamily_one_tmul]
    exact Stacks.Divisors.zeroScheme_pullback g D.L (D.sectionOf v)
  ext z
  simp only [FamilyDivisors.divisorSet, div, Scheme.IdealSheafData.mem_supportSet_iff_mem_support,
    Scheme.IdealSheafData.support_comap]
  rfl

/-- A geometrically irreducible covering component of the original
geometric variety admits irreducible sections with all coordinates in
any sufficiently large prescribed finite subfield of the ambient field. -/
theorem geometricCover_bertini_irreducibleSection_overLargeSubfield_units
    (D : FamilyDivisors.{0,0}) (h : D.Hypotheses)
    (Ω : Type) [Field Ω] [Algebra D.k Ω] [Algebra.IsAlgebraic D.k Ω]
    {Y : Scheme.{0}} (g : Y ⟶ (D.baseChangeFamily Ω).X) [IsFinite g] [Etale g] [Surjective g]
    (geom : GeometricallyIrreducible (g ≫ (D.baseChangeFamily Ω).toBase)) :
    let A := D.baseChangeFamily Ω
    ∃ N : ℕ, ∀ (K : Type) [Field K] [Finite K] (j : K →+* Ω), N < Nat.card K →
      ∃ a : Fin (Module.finrank A.k A.V) → K,
        (∀ i, a i ≠ 0) ∧ IsIrreducible (g ⁻¹' A.divisorSet (∑ i, (show A.k from j (a i)) • A.basis i)) := by
  let A := D.baseChangeFamily Ω
  let B := A.pullbackAlong g
  let hB := bertiniHypotheses_pullback_finiteEtale A (bertiniHypotheses_algebraicBaseChange D h Ω) g geom
  obtain ⟨U,hU,good⟩ := hB.forGeneral_geometricallyIrreducible
  obtain ⟨N,large⟩ := bertiniOpen_geometricPoint_overLargeSubfield_units B U hU
  refine ⟨N,fun K _ _ j card ↦ ?_⟩
  obtain ⟨a,nonzero,ha⟩ := large K j card
  let c : Fin (Module.finrank B.k B.V) → B.k := j ∘ a
  have irr := B.isIrreducible_divisorSet_of_geometricallyIrreducible c (good B.k c ha c rfl)
  refine ⟨a,nonzero,?_⟩
  have eq (v : A.V) : B.divisorSet v = g ⁻¹' A.divisorSet v := by
    ext z
    simp only [B,FamilyDivisors.divisorSet,FamilyDivisors.divisor_pullbackAlong,
      Scheme.IdealSheafData.mem_supportSet_iff_mem_support,Scheme.IdealSheafData.support_comap]
    rfl
  exact eq _ ▸ irr

theorem geometricCover_bertini_irreducibleSection_overLargeSubfield
    (D : FamilyDivisors.{0,0}) (h : D.Hypotheses)
    (Ω : Type) [Field Ω] [Algebra D.k Ω] [Algebra.IsAlgebraic D.k Ω]
    {Y : Scheme.{0}} (g : Y ⟶ (D.baseChangeFamily Ω).X) [IsFinite g] [Etale g] [Surjective g]
    (geom : GeometricallyIrreducible (g ≫ (D.baseChangeFamily Ω).toBase)) :
    let A := D.baseChangeFamily Ω
    ∃ N : ℕ, ∀ (K : Type) [Field K] [Finite K] (j : K →+* Ω), N < Nat.card K →
      ∃ a : Fin (Module.finrank A.k A.V) → K,
        IsIrreducible (g ⁻¹' A.divisorSet (∑ i, (show A.k from j (a i)) • A.basis i)) := by
  obtain ⟨N,good⟩ := geometricCover_bertini_irreducibleSection_overLargeSubfield_units D h Ω g geom
  refine ⟨N,fun K _ _ j large ↦ ?_⟩
  obtain ⟨a,_,irr⟩ := good K j large
  exact ⟨a,irr⟩

end DimensionGrowth
