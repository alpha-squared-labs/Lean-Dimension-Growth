/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonMiddleReduction
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.PerfectTowerSystem
import all StacksFrontier.Homology.DerivedCategory.InverseSystem.PerfectTower.TraceFormula
import StacksFrontier.Homology.ExtendScalars.DerivedHomology
import Mathlib.NumberTheory.Padics.RingHoms

/-! The perfect tower of finite coefficient complexes gives the integral
model and compares its rational middle cohomology to its first level.
The argument applies in the module universe of geometric étale cohomology. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Module CochainComplex.DerivedExtensionScalars
open Stacks.InverseSystem StacksDraft.Perfect
open scoped TensorProduct
namespace DimensionGrowth.Marmon
universe v
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def flatFibreChange {R A k : Type} [CommRing R] [Field A] [Field k]
    (f : R →+* A) (g : A →+* k) (h : R →+* k) (comp : g.comp f = h)
    (C : DerivedCategory (ModuleCat.{v} R)) (coherent : StacksDraft.PseudoCoherence.IsPseudoCoherent C)
    (i : ℤ) : fibreCohomology h C i ≅ (ModuleCat.extendScalars.{0,0,v} g).obj (fibreCohomology f C i) := by
  let : Algebra A k := g.toAlgebra
  have flat : g.Flat := by change Module.Flat A k; infer_instance
  let D := totalDerivedExtensionScalars.{0,0,v} f
  let e := (totalDerived_comp_of_isPseudoCoherent_of_eq.{0,v} comp D
    (totalDerivedExtensionScalars.{0,0,v} g) (totalDerivedExtensionScalars.{0,0,v} h) coherent).some
  exact (DerivedCategory.homologyFunctor (ModuleCat.{v} k) i).mapIso e.symm ≪≫
    derivedExtensionScalarsHomologyIso.{0,0,v} g flat (D.functor.obj C) i

/-- A residue field extension computes the same Betti number as the
residue field of the local ring itself. -/
theorem fibreRank_le_closedFibre {R K k : Type} [CommRing R] [IsLocalRing R] [Field K] [Field k]
    (φ : R →+* K) (f : R →+* k) (ker : IsLocalRing.maximalIdeal R ≤ RingHom.ker f)
    (C : DerivedCategory (ModuleCat.{v} R)) (coherent : StacksDraft.PseudoCoherence.IsPseudoCoherent C)
    (i : ℤ) : finrank K (fibreCohomology φ C i) ≤ finrank k (fibreCohomology f C i) := by
  let κ := IsLocalRing.ResidueField R
  let g : κ →+* k := Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) f ker
  let : Algebra κ k := g.toAlgebra
  let comparison := flatFibreChange (IsLocalRing.residue R) g f rfl C coherent i
  have same : finrank k ((ModuleCat.extendScalars.{0,0,v} g).obj (fibreCohomology (IsLocalRing.residue R) C i)) =
      finrank κ (fibreCohomology (IsLocalRing.residue R) C i) := Module.finrank_baseChange
  exact (fibreRank_le_residue φ C coherent i).trans_eq
    (same.symm.trans comparison.toLinearEquiv.finrank_eq.symm)

/-- A compatible tower of perfect complexes over the binary residue
rings has one perfect integral lift, for all precisions and degrees.
Its cohomology is the inverse limit of the level cohomology. -/
theorem perfectTower_integralModel (T : PerfectTower.{v} 2) :
    ∃ C : DerivedCategory (ModuleCat.{v} ℤ_[2]), IsPerfect C ∧
      (∀ i, Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{v} ℤ_[2]) i).obj C ≅
        ModuleCat.of ℤ_[2] (limitCohomology T i))) ∧
      ∀ n, Nonempty ((totalDerivedExtensionScalars.{0,0,v} (PadicInt.toZModPow (p := 2) (n+1))).functor.obj C ≅ T.obj n) := by
  let : HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{v} ℤ_[2]) :=
    moduleCat_hasExactLimitsOfShape_discrete ℤ_[2] ℕ
  let : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{v} ℤ_[2])) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  obtain ⟨C,p,_,perfect,base,_,cohomology⟩ := exists_perfect_limit_with_homology T
  refine ⟨C,perfect,fun i ↦ ⟨(cohomology i).choose⟩,fun n ↦ ?_⟩
  exact ⟨asIso (StacksDraft.DerivedInverseLimit.derivedBaseChangeComparison
    (PadicInt.toZModPow (n+1)) (p ≫ Pi.π _ n))⟩

/-- The rank of the rationalized inverse limit in each degree is at
most the actual binary Betti number of that same perfect tower. -/
theorem perfectTower_rationalRank_le_binary (T : PerfectTower.{v} 2) (i : ℤ) :
    finrank ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] limitCohomology T i) ≤
      finrank (ZMod 2) (levelCohomology T i 0) := by
  obtain ⟨C,perfect,model,levels⟩ := perfectTower_integralModel T
  let φ := algebraMap ℤ_[2] ℚ_[2]
  have flat : φ.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  let rational := derivedExtensionScalarsHomologyIso.{0,0,v} φ flat C i ≪≫
    (ModuleCat.extendScalars.{0,0,v} φ).mapIso (model i).some
  let f : ℤ_[2] →+* ZMod 2 := PadicInt.toZModPow 1
  have ker : IsLocalRing.maximalIdeal ℤ_[2] ≤ RingHom.ker f := by
    rw [PadicInt.maximalIdeal_eq_span_p, show RingHom.ker f = Ideal.span {(2 : ℤ_[2]) ^ 1} from PadicInt.ker_toZModPow 1, pow_one]
    exact le_rfl
  let first := (DerivedCategory.homologyFunctor (ModuleCat.{v} (ZMod 2)) i).mapIso (levels 0).some
  exact rational.toLinearEquiv.finrank_eq.symm.le.trans ((fibreRank_le_closedFibre φ f ker C
    (isPseudoCoherent_of_isPerfect C perfect) i).trans_eq first.toLinearEquiv.finrank_eq)

/-- The same integral lift realizes the complexified rational inverse
limit and the first residue module, with the canonical residue-field action. -/
theorem perfectTower_comparedFibres (T : PerfectTower.{v} 2) (ι : ℚ_[2] →+* ℂ) :
    ∃ C : DerivedCategory (ModuleCat.{v} ℤ_[2]), IsPerfect C ∧ ∀ i : ℤ,
      Nonempty (fibreCohomology (ι.comp (algebraMap ℤ_[2] ℚ_[2])) C i ≅
        (ModuleCat.extendScalars.{0,0,v} ι).obj
          (ModuleCat.of ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] limitCohomology T i))) ∧
      Nonempty (fibreCohomology (IsLocalRing.residue ℤ_[2]) C i ≅
        (ModuleCat.restrictScalars (PadicInt.residueField (p := 2)).toRingHom).obj (levelCohomology T i 0)) := by
  obtain ⟨C,perfect,H,levels⟩ := perfectTower_integralModel T
  refine ⟨C,perfect,fun i ↦ ?_⟩
  have coh := isPseudoCoherent_of_isPerfect C perfect
  let φ := algebraMap ℤ_[2] ℚ_[2]
  let f : ℤ_[2] →+* ZMod 2 := PadicInt.toZModPow 1
  let e := PadicInt.residueField (p := 2)
  have comp : e.toRingHom.comp (IsLocalRing.residue ℤ_[2]) = f := by
    rw [← PadicInt.toZMod_eq_residueField_comp_residue]
    apply ZMod.ringHom_eq_of_ker_eq
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      show RingHom.ker f = Ideal.span {(2 : ℤ_[2]) ^ 1} from PadicInt.ker_toZModPow 1, pow_one]
    rfl
  let adj : ModuleCat.extendScalars.{0,0,v} e.toRingHom ⊣ ModuleCat.restrictScalars e.toRingHom :=
    ModuleCat.extendRestrictScalarsAdj _
  have : (ModuleCat.extendScalars.{0,0,v} e.toRingHom).IsEquivalence := adj.isEquivalence_left_of_isEquivalence_right
  let red := (flatFibreChange _ _ _ comp C coh i).symm ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{v} (ZMod 2)) i).mapIso (levels 0).some
  let generic := derivedExtensionScalarsHomologyIso.{0,0,v} φ
    (RingHom.flat_algebraMap_iff.mpr inferInstance) C i ≪≫ (ModuleCat.extendScalars.{0,0,v} φ).mapIso (H i).some
  exact ⟨⟨flatFibreChange φ ι _ rfl C coh i ≪≫ (ModuleCat.extendScalars.{0,0,v} ι).mapIso generic⟩,
    ⟨asIso (adj.unit.app _) ≪≫ (ModuleCat.restrictScalars e.toRingHom).mapIso red⟩⟩

end DimensionGrowth.Marmon
