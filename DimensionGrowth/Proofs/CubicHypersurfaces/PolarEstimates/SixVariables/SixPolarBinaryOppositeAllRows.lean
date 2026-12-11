/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryZeroCorrection
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOppositeRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeRows
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeilBound

/-! The complete opposite scalar sum on the original five-polar open
set. A finite or infinite geometric base determines which unrestricted
opposite estimate applies at zero ternary displacement. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel

private def unrestrictedTable : List (ℝ × ℕ) :=
  oppositeRankTable 10 (fun m ↦ 7-m)++oppositeRankTable 10 baseLineOppositeCost

def binaryOppositeTable : List (ℝ × ℕ) := (nonzeroOppositeTable++unrestrictedTable)++zeroCorrectionTable

theorem binaryOppositeTable_fifth : ∀ a∈binaryOppositeTable,6*a.1-a.2≤34 := by
  intro a mem
  simp only [binaryOppositeTable,unrestrictedTable,List.mem_append] at mem
  rcases mem with ((hn|hf|hi)|hz)
  · exact nonzeroOppositeTable_fifth a hn
  · exact finiteBaseSixOpposite_fifth a hf
  · exact baseLineOpposite_fifth a hi
  · exact zeroCorrectionTable_fifth a hz

private theorem padRows {k : Type} [Field k] [Fintype k] {G : Vec k 20 → ℂ}
    {S T : List (ℝ × ℕ)} {b B : ℕ} {C : ℝ} (given : rows G S b C) (sub : ∀ a∈S,a∈T)
    (width : b≤B) (dim : 20≤B) : rows G T B C := by
  classical
  obtain ⟨E,bounded,read⟩ := given
  let A (a : ℝ × ℕ) := if a∈S then E a else ∅
  refine ⟨A,?_,?_⟩
  · intro a _
    by_cases on : a∈S
    · simp only [A,ite_eq_left on]
      exact ⟨(bounded a on).1.enlarge width,(bounded a on).2⟩
    simp only [A,ite_eq_right on]
    exact ⟨⟨dim,[],by simp,by simp,by simp⟩,Or.inl rfl⟩
  intro s
  obtain ⟨a,ha,mem,cap⟩ := read s
  exact ⟨a,sub a ha,by simpa [A,ha] using mem,cap⟩

/-- All original displacements and frequencies, including the origin.
The numeric table is fixed before the field, form, frame and character. -/
theorem scalarPiece_opposite_allRows :
    ∃ B,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (M : SixPolarBinaryModel k) (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))),
      F.IsHomogeneous 3 → geomNormal F 4 6 (fun m ↦ m.genericallyFinite) →
      (∀ a w x,eval (e.symm (a,Fin.append w x)) F=dot a (M.ternary.mapValue x)+M.tailValue w x) →
      ringChar k≠2 → ∀ (ψ : AddChar k ℂ),ψ≠1 → rows (fun s : Vec k (10+10) ↦
        scalarPiece ψ F {y | M.ternary.mapValue (back (m:=2) (e y).2)≠0}
          (fun _ _ b r ↦ r≠0 ∧ b= -r) (front s) (back s)) binaryOppositeTable B 8 := by
  classical
  obtain ⟨A,nonzero⟩ := scalarPiece_opposite_nonzeroRows
  obtain ⟨B,_,finite⟩ := finiteBaseSix_oppositeFixedRows quadraticAndScalarSums_proved
  obtain ⟨D,_,infinite⟩ := sixQuaternary_baseLine_oppositeFixedRows
  let J := 20+B+D
  refine ⟨(A+J)+209,?_⟩
  intro k _ _ _ _ M F e hom geo form odd ψ nt
  obtain ⟨m,model,gen⟩ := geo
  let Z (U : Set (Vec k 10)) (s : Vec k (10+10)) := scalarPiece ψ F U (fun _ _ b r ↦ r≠0 ∧ b= -r) (front s) (back s)
  let S := {y : Vec k 10 | M.ternary.mapValue (back (m:=2) (e y).2)≠0}
  let full (s : Vec k (10+10)) := if front (m:=10) s=0 then 0 else Z Set.univ s
  have ordinary : rows full unrestrictedTable J 2 := by
    by_cases small : m.base.Finite
    · exact padRows (finite k F ψ hom ⟨m,model,small,gen⟩ nt odd) (fun a ha ↦ List.mem_append_left _ ha)
        (by dsimp [J];omega) (by dsimp [J];omega)
    exact padRows (infinite k F ψ hom ⟨m,model,small⟩ nt odd) (fun a ha ↦ List.mem_append_right _ ha)
      (by dsimp [J];omega) (by dsimp [J];omega)
  let p (s : Vec k (10+10)) := back (m:=2) (e (front s)).2
  let part (s : Vec k (10+10)) := if p s=0 then full s else 0
  have clipped : rows part unrestrictedTable J 2 := by
    obtain ⟨sets,bounds,covers⟩ := ordinary
    refine ⟨sets,bounds,fun s ↦ ?_⟩
    obtain ⟨a,hit,mem,cap⟩ := covers s
    refine ⟨a,hit,mem,?_⟩
    by_cases z : p s=0
    · simpa [part,z] using cap
    rw [show part s=0 from ite_eq_right z,norm_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have nz := nonzero k M F e form odd ψ nt
  have joined := rows_add (by norm_num : (0:ℝ)≤4) (by norm_num : (0:ℝ)≤2) nz clipped
  have all := rows_add (by norm_num : (0:ℝ)≤4+2) (by norm_num : (0:ℝ)≤2) joined (M.zeroCorrection_rows F e form ψ nt)
  have eq (s : Vec k (10+10)) : ((if p s=0 then 0 else Z S s)+part s)+M.zeroCorrection F e ψ s=Z S s := by
    change ((if p s=0 then 0 else Z S s)+(if p s=0 then full s else 0))+
      (if p s=0 then Z S s-full s else 0)=_
    by_cases z : p s=0 <;> simp [z]
  change rows (Z S) binaryOppositeTable _ 8
  convert all using 1
  · exact funext (fun s ↦ (eq s).symm)
  · simp [binaryOppositeTable,List.append_assoc]
  · norm_num

end DimensionGrowth.SixPolarBinaryModel
