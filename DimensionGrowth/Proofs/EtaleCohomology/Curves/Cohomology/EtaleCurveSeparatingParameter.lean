/-
The singleton basis calculation follows the Tau Ceti contributors,
FieldTheory.Separable.TranscendenceDegreeOne, revision 76161b5b,
copyright 2026, licensed under Apache 2.0.
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurveDivisorParameter
public import Mathlib.FieldTheory.SeparablyGenerated

/-! A separating transcendental coordinate on the function field of a
geometric integral curve. Its finite separable normalization has only
finitely many ramified parameter fibres. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.EtaleCompactSections

/-- On an integral curve locally of finite type over a perfect field one
can choose a single parameter with a finite separable extension of function
fields, including in positive characteristic. -/
theorem geometricCurve_separatingParameter {k : Type} [Field k] [PerfectField k]
    {C : Scheme.{0}} [IsIntegral C] (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (dim : topologicalKrullDim C = 1) :
    letI := (EtaleField.functionFieldConstants f).toAlgebra
    ∃ t : C.functionField, Transcendental k t ∧
      FiniteDimensional (IntermediateField.adjoin k {t}) C.functionField ∧
        Algebra.IsSeparable (IntermediateField.adjoin k {t}) C.functionField := by
  let := (EtaleField.functionFieldConstants f).toAlgebra
  obtain ⟨g,over,finite⟩ := EtaleField.geometricFunctionField_finite_parameter f dim
  let := g.toAlgebra
  let : FiniteDimensional (RatFunc k) C.functionField := finite
  let : IsScalarTower k (RatFunc k) C.functionField := .of_algebraMap_eq' over.symm
  let : Algebra.EssFiniteType (Polynomial k) (RatFunc k) :=
    .of_isLocalization (RatFunc k) (nonZeroDivisors (Polynomial k))
  let : Algebra.EssFiniteType k (RatFunc k) := .comp k (Polynomial k) (RatFunc k)
  let : Algebra.EssFiniteType k C.functionField := .comp k (RatFunc k) C.functionField
  let : Algebra.IsAlgebraic (Polynomial k) (RatFunc k) :=
    IsLocalization.isAlgebraic (RatFunc k) (nonZeroDivisors (Polynomial k))
  have line : Algebra.trdeg k (RatFunc k) = 1 := by
    simpa using ((IsTranscendenceBasis.polynomial PUnit.{1} k).algebraMap_comp
      (A := RatFunc k)).cardinalMk_eq_trdeg.symm
  have degree : Algebra.trdeg k C.functionField = 1 := by
    rw [← trdeg_add_eq k (RatFunc k) (A := C.functionField),
      trdeg_eq_zero (R := RatFunc k),add_zero,line]
  obtain ⟨s,hs,sep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k C.functionField
  have card : s.card = 1 := Nat.cast_injective (R := Cardinal.{0}) (by
    simpa only [Cardinal.mk_fintype,Fintype.card_coe,Nat.cast_one] using hs.cardinalMk_eq_trdeg.trans degree)
  obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp card
  have tr := hs.1.transcendental ⟨t,Finset.mem_singleton_self t⟩
  rw [Finset.coe_singleton] at sep
  exact ⟨t,tr,geometricCurve_finite_over_parameter f dim t tr,sep⟩

/-- The separating parameter represented by a rational-function-field
embedding, carrying both finiteness and separability to the actual
function field. -/
theorem geometricCurve_separatingRationalMap {k : Type} [Field k] [PerfectField k]
    {C : Scheme.{0}} [IsIntegral C] (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (dim : topologicalKrullDim C = 1) :
    letI := (EtaleField.functionFieldConstants f).toAlgebra
    ∃ g : RatFunc k →ₐ[k] C.functionField, Transcendental k (g RatFunc.X) ∧
      (letI := g.toRingHom.toAlgebra
       FiniteDimensional (RatFunc k) C.functionField ∧ Algebra.IsSeparable (RatFunc k) C.functionField) := by
  let := (EtaleField.functionFieldConstants f).toAlgebra
  obtain ⟨t,tr,fin,sep⟩ := geometricCurve_separatingParameter f dim
  let L := IntermediateField.adjoin k {t}
  let e := RatFunc.algEquivOfTranscendental t tr
  let g := (IntermediateField.val L).comp e.toAlgHom
  have eg : g RatFunc.X = t := RatFunc.algEquivOfTranscendental_X t tr
  refine ⟨g,eg ▸ tr,?_⟩
  let := g.toRingHom.toAlgebra
  let := e.toRingHom.toAlgebra
  have : IsScalarTower (RatFunc k) L C.functionField := .of_algebraMap_eq' rfl
  have : Module.Finite (RatFunc k) L := RingHom.Finite.of_surjective e.toRingHom e.surjective
  have : Module.Finite L C.functionField := fin
  have : Algebra.IsSeparable L C.functionField := sep
  exact ⟨Module.Finite.trans L _,Algebra.IsSeparable.of_equiv_equiv
    e.symm.toRingEquiv (RingEquiv.refl C.functionField) (RingHom.ext fun a ↦
      congrArg (fun z : L ↦ (z : C.functionField)) (e.apply_symm_apply a))⟩

end DimensionGrowth.EtaleCompactSections
