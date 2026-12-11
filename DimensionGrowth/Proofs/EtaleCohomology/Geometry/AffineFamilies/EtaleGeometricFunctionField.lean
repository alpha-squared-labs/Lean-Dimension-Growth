/-
The compatibility of the scalar maps on an affine open follows TauCeti
76161b5b, AlgebraicGeometry/Scheme/BaseAlgebra, copyright (c) 2026
The Tau Ceti contributors, licensed under Apache 2.0.
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldBrauer
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.Topology.KrullDimension.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! A one-dimensional integral scheme locally of finite type over a field
admits a rational parameter on its function field. We choose a positive
dimensional affine chart using the open-cover formula for Krull dimension. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory

namespace DimensionGrowth.EtaleField

universe u

/-- Every extension of transcendence degree one is algebraic over some copy of k(t). -/
theorem algebraic_parameter_of_trdeg_one (k F : Type u) [Field k] [Field F]
    [Algebra k F] (htr : Algebra.trdeg k F = 1) :
    ∃ f : RatFunc k →ₐ[k] F, letI := f.toRingHom.toAlgebra; Algebra.IsAlgebraic (RatFunc k) F := by
  let : Algebra.Transcendental k F := trdeg_ne_zero_iff.mp (htr ▸ one_ne_zero)
  obtain ⟨x,hx⟩ := Algebra.Transcendental.transcendental (R := k) (A := F)
  let f := (IntermediateField.adjoin k {x}).val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom
  refine ⟨f,?_⟩
  let := f.toRingHom.toAlgebra
  let : IsScalarTower k (RatFunc k) F := .of_algebraMap_eq fun a ↦ (f.commutes a).symm
  let : Algebra.IsAlgebraic (Polynomial k) (RatFunc k) :=
    IsLocalization.isAlgebraic (RatFunc k) (nonZeroDivisors (Polynomial k))
  have hr : Algebra.trdeg k (RatFunc k) = 1 := by
    simpa using ((IsTranscendenceBasis.polynomial PUnit.{u+1} k).algebraMap_comp
      (A := RatFunc k)).cardinalMk_eq_trdeg.symm
  have eq := trdeg_add_eq k (RatFunc k) (A := F)
  rw [htr,hr] at eq
  have hz : Algebra.trdeg (RatFunc k) F = 0 := by
    rcases Cardinal.add_eq_left_iff.mp eq with h | h
    · exact (Cardinal.one_lt_aleph0.2 ((le_max_left _ _).trans h)).elim
    · exact h
  exact trdeg_eq_zero_iff.mp hz

private theorem finite_parameter_of_trdeg_one (k F : Type u) [Field k] [Field F]
    [Algebra k F] [Algebra.EssFiniteType k F] (htr : Algebra.trdeg k F = 1) :
    ∃ f : RatFunc k →ₐ[k] F, letI := f.toRingHom.toAlgebra; FiniteDimensional (RatFunc k) F := by
  obtain ⟨f,algebraic⟩ := algebraic_parameter_of_trdeg_one k F htr
  refine ⟨f,?_⟩
  let := f.toRingHom.toAlgebra
  let : IsScalarTower k (RatFunc k) F := .of_algebraMap_eq fun a ↦ (f.commutes a).symm
  let : Algebra.IsAlgebraic (RatFunc k) F := algebraic
  let : Algebra.EssFiniteType (RatFunc k) F := Algebra.EssFiniteType.of_comp k (RatFunc k) F
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

section Parameter

variable {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (p : C ⟶ Spec (.of k)) [LocallyOfFiniteType p]

/-- Pullback of constants along the structure morphism, followed by taking
the germ at the generic point. -/
def functionFieldConstants : k →+* C.functionField :=
  letI : Nonempty (⊤ : C.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
  ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ C.germToFunctionField ⊤).hom

/-- A rational parameter on the function field respects the given map to
`Spec k`. No smoothness, properness, or separability of the extension is needed. -/
theorem geometricFunctionField_finite_parameter (dim : topologicalKrullDim C = 1) :
    ∃ f : RatFunc k →+* C.functionField,
      f.comp (algebraMap k (RatFunc k)) = functionFieldConstants p ∧
      (letI := f.toAlgebra; FiniteDimensional (RatFunc k) C.functionField) := by
  classical
  choose U aff mem _ using fun x : C ↦
    exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) (by trivial)
  have cover := TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding
    (fun x : C ↦ ((↑) : U x → C)) (fun x ↦ (U x).isOpen.isOpenEmbedding_subtypeVal)
    (fun x ↦ ⟨x,⟨x,mem x⟩,rfl⟩)
  have pos : ∃ x : C, 0 < topologicalKrullDim (U x) := by
    by_contra! h
    have e := cover.trans_le (iSup_le fun i ↦ h i)
    rw [dim] at e
    exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) e
  obtain ⟨x,hpos⟩ := pos
  let V := U x
  let : Nonempty V := ⟨⟨x,mem x⟩⟩
  let A := Γ(C, V)
  let φ := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ V le_top).hom
  let : Algebra k A := φ.toAlgebra
  let : Algebra.FiniteType k A := p.finiteType_ΓSpecIso_inv_comp_appLE (aff x)
  let : IsFractionRing A C.functionField := functionField_isFractionRing_of_isAffineOpen C V (aff x)
  let : Algebra k C.functionField := (functionFieldConstants p).toAlgebra
  let : IsScalarTower k A C.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    have gg : p.appLE ⊤ V le_top ≫ C.germToFunctionField V =
        p.appTop ≫ C.germToFunctionField ⊤ := by
      simp only [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
      rfl
    exact RingHom.ext fun a ↦ (ConcreteCategory.congr_hom gg ((Scheme.ΓSpecIso (.of k)).inv a)).symm
  let : Algebra.EssFiniteType A C.functionField := .of_isLocalization _ (nonZeroDivisors A)
  let : Algebra.EssFiniteType k C.functionField := .comp k A C.functionField
  have dimV : topologicalKrullDim V = ringKrullDim A :=
    ((aff x).isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A)
  have up := (le_iSup (fun y : C ↦ topologicalKrullDim (U y)) x).trans_eq (cover.symm.trans dim)
  change 0 < topologicalKrullDim V at hpos
  change topologicalKrullDim V ≤ 1 at up
  rw [dimV, finiteType_dimension_eq_trdeg (k := k)] at hpos up
  have n0 : 0 < (Algebra.trdeg k A).toNat := by exact_mod_cast hpos
  have n1 : (Algebra.trdeg k A).toNat ≤ 1 := by exact_mod_cast up
  have hr : Algebra.trdeg k A = 1 := by
    rw [← Cardinal.cast_toNat_of_lt_aleph0 trdeg_lt_aleph0_of_finiteType,
      show (Algebra.trdeg k A).toNat = 1 by omega]
    rfl
  let : Algebra.IsAlgebraic A C.functionField := IsLocalization.isAlgebraic _ (nonZeroDivisors A)
  have tr : Algebra.trdeg k C.functionField = 1 := by
    rw [← trdeg_add_eq k A (A := C.functionField), trdeg_eq_zero (R := A), add_zero, hr]
  obtain ⟨f,hf⟩ := finite_parameter_of_trdeg_one k C.functionField tr
  exact ⟨f.toRingHom, f.comp_algebraMap, hf⟩

end Parameter

variable {k : Type} [Field k] {C : Scheme.{0}} [IsIntegral C]
    (p : C ⟶ Spec (.of k)) [LocallyOfFiniteType p]

include p in
/-- The generic point of an integral geometric curve has vanishing second
étale cohomology of the unit sheaf in every characteristic. -/
theorem geometricFunctionField_units_H2 [IsAlgClosed k] (dim : topologicalKrullDim C = 1) :
    Subsingleton (Sheaf.H.{0} (EtaleCompactSections.etaleUnits (Spec C.functionField)) 2) := by
  obtain ⟨f,_,hf⟩ := geometricFunctionField_finite_parameter p dim
  let := f.toAlgebra
  let : FiniteDimensional (RatFunc k) C.functionField := hf
  exact etaleUnits_H2_subsingleton k C.functionField

end DimensionGrowth.EtaleField
