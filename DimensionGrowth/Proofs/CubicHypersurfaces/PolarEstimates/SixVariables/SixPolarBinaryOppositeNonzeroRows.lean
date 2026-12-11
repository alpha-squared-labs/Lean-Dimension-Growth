/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryCriticalLocus
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOriginalCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeRankLocus
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports

/-! The nonzero ternary displacements of the regular-endpoint opposite
scalar piece satisfy the endpoint incidence estimates for quadratic outputs fifth-power row budget in the
original twenty displacement and frequency coordinates. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel

private def nonzeroOppositeRow : Fin 4 → ℝ × ℕ := ![(5,0),(6,2),(13/2,7),(7,8)]
def nonzeroOppositeTable : List (ℝ × ℕ) := finiteSupportTable nonzeroOppositeRow

theorem nonzeroOppositeTable_fifth : ∀ a∈nonzeroOppositeTable,6*a.1-a.2≤34 := by
  intro a mem
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem nonzeroOppositeRow a).mp mem
  fin_cases i <;> norm_num [nonzeroOppositeRow]

theorem scalarPiece_opposite_nonzeroRows :
    ∃ B,∀ (k : Type) [Field k] [Fintype k] (M : SixPolarBinaryModel k) (F : Poly k 10)
      (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))),
      (∀ a w x,eval (e.symm (a,Fin.append w x)) F=dot a (M.ternary.mapValue x)+M.tailValue w x) →
      ringChar k≠2 → ∀ (ψ : AddChar k ℂ),ψ≠1 → rows (fun s : Vec k (10+10) ↦
        if back (m:=2) (e (front s)).2=0 then 0 else
        scalarPiece ψ F {y | M.ternary.mapValue (back (m:=2) (e y).2)≠0}
          (fun _ _ b r ↦ r≠0 ∧ b= -r) (front s) (back s)) nonzeroOppositeTable B 4 := by
  classical
  obtain ⟨B₂,support⟩ := scalarPiece_opposite_factor_rows
  obtain ⟨B₇,rank⟩ := oppositeTransform_nonzero_rows
  obtain ⟨B₈,stationary⟩ := oppositeTransform_nonzero_stationaryLocus
  let B := 21+B₂+B₇+B₈
  refine ⟨20+Fintype.card (Fin 4)*(20+B)+Fintype.card (Fin 4),?_⟩
  intro k _ _ M F e form odd ψ nt
  obtain ⟨S₂,cx₂,cod₂,two⟩ := support k M F e form odd
  obtain ⟨S₇,cx₇,cod₇,seven⟩ := rank k M odd
  obtain ⟨S₈,cx₈,cod₈,eight⟩ := stationary k M odd
  obtain ⟨L,surL,read⟩ := opposite_parameterCoordinates e
  let φ := algebraMap k (Alg k)
  let P := (L.toMatrix'.map φ).mulVecLin
  let hd := LinearMap.funLeft k k (Fin.castAdd 8 : Fin 12 → Fin 20)
  let Q := ((hd.comp L).toMatrix'.map φ).mulVecLin
  have surP := geometricQuotient_surjective L surL
  have surQ := geometricQuotient_surjective (hd.comp L) ((LinearMap.funLeft_surjective_of_injective k k _
    (Fin.castAdd_injective 12 8)).comp surL)
  let U : Fin 4 → Set (Vec (Alg k) 20) := ![Set.univ,S₂,Q ⁻¹' S₇,P ⁻¹' S₈]
  apply rows_of_finiteSupports (b:=B) nonzeroOppositeRow U _ 4 (fun i ↦ by fin_cases i <;> decide)
  · intro i
    fin_cases i
    · let whole : Chart (Alg k) 20 := ⟨[],[]⟩
      exact ⟨by dsimp [B];omega,[whole],by simp [B];omega,by simp [whole,Chart.bounded],by simp [U,whole,Chart.carrier]⟩
    · exact cx₂.enlarge (by dsimp [B];omega)
    · exact (complexity_linearPullback Q cx₇).enlarge (by dsimp [B];omega)
    · exact (complexity_linearPullback P cx₈).enlarge (by dsimp [B];omega)
  · intro i
    fin_cases i
    · exact Or.inr ⟨by decide,by simp [U,nonzeroOppositeRow,affineDim_univ]⟩
    · exact cod₂
    · exact codimAtLeast_surjectivePreimage Q surQ cod₇
    · exact codimAtLeast_surjectivePreimage P surP cod₈
  · intro s
    let x : Vec k 10 := front s
    let y : Vec k 10 := back s
    let p : Vec k 3 := back (e x).2
    let h : Vec k 2 := front (e x).2
    let v := normalCovector e y
    let w : Vec k 2 := front (tangentCovector e y)
    let d := (e x).1
    let l : Vec k 3 := back (tangentCovector e y)
    let q := residueSize k
    have q1 : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos
    have qp : 0<q := lt_of_lt_of_le zero_lt_one q1
    have app : Fin.append x y=s := Fin.append_castAdd_natAdd
    change ∃ i,geomGrid (U i) s ∧ ‖if p=0 then 0 else scalarPiece ψ F
      {y | M.ternary.mapValue (back (m:=2) (e y).2)≠0} (fun _ _ b r ↦ r≠0 ∧ b= -r) x y‖ ≤ 4*q^(nonzeroOppositeRow i).1
    by_cases np : p=0
    · refine ⟨0,Set.mem_univ _,?_⟩
      rw [ite_eq_left np,norm_zero]
      positivity
    simp only [ite_eq_right np]
    have t₂ := (two ψ nt x y).1
    rw [app] at t₂
    by_cases in₂ : geomGrid S₂ s
    · have orig := M.scalarPiece_opposite F e form ψ nt x y
      rw [orig]
      have point := seven ψ nt p l v d h w np
      let a := Fin.append (Fin.append p h) (Fin.append v w)
      let z := Fin.append a (Fin.append d l)
      have ls : L s=z := read s
      have qs : Q (extendVec φ s)=extendVec φ a := by
        rw [show Q (extendVec φ s)=extendVec φ ((hd.comp L) s) from geometricQuotient_extendVec (hd.comp L) s]
        apply congrArg (extendVec φ)
        change hd (L s)=a
        rw [ls]
        exact funext (Fin.append_left a (Fin.append d l))
      have ps : P (extendVec φ s)=extendVec φ z := (geometricQuotient_extendVec L s).trans (congrArg (extendVec φ) ls)
      have simple {N : ℕ} {t : ℝ} (bd : t≤q^N) : t≤4*q^(N:ℝ) := by
        rw [Real.rpow_natCast]
        nlinarith [pow_nonneg qp.le N]
      by_cases in₇ : geomGrid S₇ a
      · by_cases in₈ : geomGrid S₈ z
        · exact ⟨3,show P (extendVec φ s)∈S₈ from ps ▸ in₈,by simpa [nonzeroOppositeRow] using simple point.1⟩
        have mid := eight ψ nt p l v d h w np in₈
        refine ⟨2,show Q (extendVec φ s)∈S₇ from qs ▸ in₇,?_⟩
        have pow : q^(13/2:ℝ)=q^6*Real.sqrt q := by
          rw [show (13/2:ℝ)=(6:ℕ)+(1/2:ℝ) by norm_num,Real.rpow_add qp,Real.rpow_natCast,Real.sqrt_eq_rpow]
        change _≤4*q^(13/2:ℝ)
        rwa [pow,←mul_assoc]
      exact ⟨1,in₂,by simpa [nonzeroOppositeRow] using simple (point.2 in₇)⟩
    refine ⟨0,Set.mem_univ _,?_⟩
    rw [t₂ in₂,norm_zero]
    positivity

end DimensionGrowth.SixPolarBinaryModel
