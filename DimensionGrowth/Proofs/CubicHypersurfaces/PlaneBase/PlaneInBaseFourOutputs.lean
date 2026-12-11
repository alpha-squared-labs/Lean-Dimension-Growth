/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalBaseDivisors
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricOriginalSquare
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.SmallCubicCones
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldReduction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The complete system of quaternary quadrics vanishing on a
projective plane, and the number-field reduction of the count with a plane in the base. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The same plane equation divides all outputs. The other factors
are independent linear forms over the field of the plane. -/
theorem quaternaryPlaneBase_factors {k : Type} [Field k] [Infinite k] {f : ℕ}
    (M : NormalForms k 4 f) (plane : containsPlane M.base) :
    ∃ a : Vec k 4,a≠0 ∧ ∃ b : Fin f → Vec k 4,LinearIndependent k b ∧
      ∀ i,M.outputs i=linForm a*linForm (b i) := by
  classical
  obtain ⟨U,three,base⟩ := plane
  have proper : U≠⊤ := by
    rintro rfl
    rw [finrank_top,finrank_fin_fun] at three
    omega
  obtain ⟨φ,nφ,inc⟩ := U.exists_le_ker_of_lt_top proper.lt_top
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nφ
  rw [finrank_fin_fun] at dim
  have ker : U=φ.ker := Submodule.eq_of_le_of_finrank_le inc (by omega)
  let a := (dotProductEquiv k (Fin 4)).symm φ
  have na : a≠0 := fun eq ↦ nφ ((dotProductEquiv k _).symm.map_eq_zero_iff.mp eq)
  have val (z) : a ⬝ᵥ z=φ z := DFunLike.congr_fun ((dotProductEquiv k _).apply_symm_apply φ) z
  have linear : (linForm a).IsHomogeneous 1 := (homogeneousSubmodule (Fin 4) k 1).sum_mem
    fun i _ ↦ (isHomogeneous_X k i).C_mul _
  have factor (i : Fin f) : ∃ w : Vec k 4,M.outputs i=linForm a*linForm w := by
    obtain ⟨h,eq⟩ := linForm_dvd_of_vanish a na (M.outputs i) (fun x hx ↦
      congrFun (quaternaryBaseLine_values M U base x (by rw [ker]; exact (val x).symm.trans hx)) i)
    have top := congrArg (homogeneousComponent 2) (eq.trans (mul_comm ..))
    rw [homogeneousComponent_eq_self (M.quadratic i),component_mul_form linear] at top
    obtain ⟨w,hw⟩ := homogeneous_one (homogeneousComponent_mem 1 h)
    exact ⟨w,by simpa [hw,mul_comm] using top⟩
  choose b form using factor
  let L := (LinearMap.mulLeft k (linForm a)).comp
    (Fintype.linearCombination k (X : Fin 4 → Poly k 4))
  have made : L ∘ b=M.outputs := by
    funext i
    rw [form]
    change linForm a*(Fintype.linearCombination k (X : Fin 4 → Poly k 4) (b i))=_
    simp [Fintype.linearCombination_apply,linForm,smul_eq_C_mul]
  exact ⟨a,na,b,LinearIndependent.of_comp L (made ▸ M.independent),form⟩

theorem quaternaryPlaneBase_outputBound {k : Type} [Field k] [Infinite k] {f : ℕ}
    (M : NormalForms k 4 f) (plane : containsPlane M.base) : f≤4 := by
  obtain ⟨_,_,_,ind,_⟩ := quaternaryPlaneBase_factors M plane
  simpa only [Fintype.card_fin,finrank_fin_fun] using ind.fintype_card_le_finrank

/-- At equality the second factors are every linear coordinate of
an invertible map. Neither the residual cubic nor its coefficients
enter this classification. -/
theorem quaternaryPlaneBase_fullSystem {k : Type} [Field k] [Infinite k] (M : NormalForms k 4 4) :
    containsPlane M.base ↔ ∃ (y : Module.Dual k (Vec k 4)) (E : Vec k 4 ≃ₗ[k] Vec k 4), y≠0 ∧
      ∀ t,M.mapValue t=y t • E t := by
  constructor
  · intro plane
    obtain ⟨a,na,b,ind,form⟩ := quaternaryPlaneBase_factors M plane
    let A := Matrix.of b
    have unit : IsUnit A := Matrix.linearIndependent_row_iff_isUnit.mp ind
    let E := LinearEquiv.ofBijective A.mulVecLin
      ⟨Matrix.mulVec_injective_iff_isUnit.mpr unit,Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩
    refine ⟨dotProductEquiv k _ a,E,(dotProductEquiv k _).map_ne_zero_iff.mpr na,fun t ↦ ?_⟩
    funext i
    change eval t (M.outputs i)=(a ⬝ᵥ t)*(b i ⬝ᵥ t)
    rw [form]
    simp [linForm,dotProduct]
  · rintro ⟨y,E,ny,values⟩
    have dim := Module.Dual.finrank_ker_add_one_of_ne_zero ny
    rw [finrank_fin_fun] at dim
    refine ⟨y.ker,by omega,fun p hp ↦ ?_⟩
    change M.mapValue p.rep=0
    rw [values,show y p.rep=0 from hp,zero_smul]

/-- Over every fixed number field the low-output epsilon cases follow
from the seven-effective cubic estimate. The full conclusion of `Claim.planeInBase`
is equivalent to its four-output sharp assertion in original height. -/
theorem planeInBase_iff_fourSharp : Claim.planeInBase ↔
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), sharp K n
      (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4 (fun M ↦ containsPlane M.base)) := by
  constructor
  · exact fun h K _ _ n ↦ (h K n).2
  intro sharpFour K _ _ n
  refine ⟨?_,sharpFour K n⟩
  apply ((basesThroughFive_of_strongCutoff strongCoefficientCutoff_proved K n).union
    (sharpFour K n).withEpsilon).monoFamily
  rintro F _ _ ⟨cod,f,M,model,base⟩
  have cap := quaternaryPlaneBase_outputBound M base
  by_cases four : f=4
  · subst f
    exact Or.inr ⟨cod,M,model,base⟩
  · have eff := BinaryOutputCoordinates.quaternaryNormal_effective_of_singularCodim cod M model
    exact Or.inl (by omega)

end DimensionGrowth
