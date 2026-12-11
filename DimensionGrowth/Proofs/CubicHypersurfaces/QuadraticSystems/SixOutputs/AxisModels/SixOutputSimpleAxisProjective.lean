/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSimpleAxisFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSimpleAxisSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputCubicAxisProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputBinaryAxisRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.ResidualSystems.SingleLineSplitZeroCentreRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports

/-! The binary simple-root rows apply at the counting prime in the original
field, with a geometric codimension-two deleted locus independent of the
additive character. They give the sharp count over any fixed number field. -/
public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth
open SixOutputMixedFrame

private theorem simpleAxis_deletedLocus {k : Type} [Field k]
    (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) :
    ∃ Z : Set (Vec (Alg k) 10),complexity Z 22 ∧ codimAtLeast Z 2 ∧
      {s : Vec k 10 | ¬geomGrid Z s}={s | values (e s).2≠0} := by
  let D := LinearMap.funLeft k k (![0,1] : Fin 2 → Fin 4)
  let L := D.comp ((LinearMap.snd k (Vec k 6) (Vec k 4)).comp e.toLinearMap)
  let φ := algebraMap k (Alg k)
  let U := (L.toMatrix'.map φ).mulVecLin
  have onto : Function.Surjective L := by
    intro a
    refine ⟨e.symm (0,![a 0,a 1,0,0]),?_⟩
    change D (e (e.symm (0,![a 0,a 1,0,0]))).2=a
    rw [e.apply_symm_apply]
    funext i;fin_cases i <;> rfl
  have pt : codimAtLeast ({0} : Set (Vec (Alg k) 2)) 2 :=
    Or.inr ⟨le_rfl,affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton _))⟩
  refine ⟨U.ker,quadricZeroCentre_linearSpace_complexity _,codimAtLeast_surjectivePreimage U
    (geometricQuotient_surjective L onto) pt,?_⟩
  ext s
  apply not_congr
  change U (extendVec φ s)=0 ↔ values (e s).2=0
  rw [show U (extendVec φ s)=extendVec φ (L s) from geometricQuotient_extendVec L s]
  constructor
  · intro eq
    have x : (e s).2 0=0 := (map_eq_zero φ).mp (congrFun eq 0)
    have y : (e s).2 1=0 := (map_eq_zero φ).mp (congrFun eq 1)
    funext j;fin_cases j <;> simp [values,x,y]
  · intro eq
    have x : (e s).2 0=0 := sq_eq_zero_iff.mp (congrFun eq 0)
    have y : (e s).2 1=0 := sq_eq_zero_iff.mp (congrFun eq 2)
    funext j;fin_cases j
    · exact (congrArg φ x).trans φ.map_zero
    · exact (congrArg φ y).trans φ.map_zero

/-- A complete split-model table yields the required effective table on the
original residue-field cubic with its geometric deleted set. -/
theorem sixOutput_simpleAxis_effective_of_splitRows
    (table : ∃ (C : ℝ) (B : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 10),F.IsHomogeneous 3 → ∀ (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
      (b c d : k), b≠0 → (∀ a x,eval (e.symm (a,x)) F=dot a (values x)+SixOutputBinaryAxis.residual b c d x) →
      3<Fintype.card k → ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 → ringChar k≠3 →
        rows (fun z : Vec k (10+10) ↦ scalarPiece ψ F {y | values (e y).2≠0}
          (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z))
          ([(5,0),(6,2),(0,0),(6,3),(13/2,5),(7,8)] ++
            finiteSupportTable (RationalPlaneZeroCentre.splitCentreRow 6)) B C) :
    SingleLineEffectiveRowsOn 6 (fun _ _ M ↦ sixOutputSimpleAxisSystem M) := by
  obtain ⟨C,B,pos,estimate⟩ := table
  refine ⟨3,22,B,_,C,pos.le,fun a ha ↦ (SixOutputPureAxis.split_row_budget a ha).trans (by norm_num),?_⟩
  intro k _ _ F high geo model
  have large : 3<ringChar k := (le_max_left ..).trans_lt high
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun h ↦ large.not_ge
    (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa using h)))⟩
  have size : 3<Fintype.card k :=
    large.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨e,b,nb,form⟩ := sixOutput_simpleAxis_polynomialFrame (Finset.univ : Finset k) (by simpa using
    (show 2<Fintype.card k by omega)) geo.1 model
  obtain ⟨Z,comp,cod,mask⟩ := simpleAxis_deletedLocus e
  refine ⟨Z,comp,cod,fun ψ nt ↦ ?_⟩
  obtain ⟨S,cert,cap⟩ := estimate k F geo.1 e (b 0) (b 1) (b 2) nb form size ψ nt (by omega) (by omega)
  refine ⟨S,cert,fun d ↦ ?_⟩
  obtain ⟨a,ha,inside,bound⟩ := cap d
  refine ⟨a,ha,inside,?_⟩
  by_cases h : front d=0
  · simpa only [h,ite_true,norm_zero] using (norm_nonneg _).trans bound
  · simpa only [h,ite_false,mask] using bound

/-- Uniform original-prime rows for each six-output model with a marked
simple zero on the rank-one axis. -/
theorem sixOutput_simpleAxis_rows :
    SingleLineEffectiveRowsOn 6 (fun _ _ M ↦ sixOutputSimpleAxisSystem M) :=
  sixOutput_simpleAxis_effective_of_splitRows SixOutputBinaryAxis.split_rows

/-- All heights and all original vertex dimensions over an arbitrary fixed
number field for the six-output simple-axis family. -/
theorem sixOutput_simpleAxis_sharp (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ geomNormal F 4 6 sixOutputSimpleAxisSystem) :=
  sixOutput_singleLine_sharp_of_systemTests (fun _ _ ↦ sixOutputSimpleAxisSystem)
    (fun _ _ _ _ h ↦ ⟨h.1,h.2.1,h.2.2.1⟩) sixOutput_simpleAxis_systemTests sixOutput_simpleAxis_rows K n

end DimensionGrowth
