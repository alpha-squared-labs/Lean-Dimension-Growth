/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantUniformGraph

/-! The six-variable regular pencil pencil as a bounded family in all eight original
geometric frequencies, before any specialization of the third compact row. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth.RatioLeray
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 700000
variable {k : Type} [Field k]
local notation "K" => Alg k
variable (P : Pencil (Alg k) 6)

def determinantFrequencyFamily : Phase k 8 2 where
  domain _ := {t | eval t (pencilPolynomial P).det ≠ 0}
  value z := pencilPhase P (front (n:=2) z) (back (m:=6) z)
  unit _ t := eval t (pencilPolynomial P).det

section Equations
local notation "J" => rename (Fin.natAdd 8 : Fin 2 → Fin 10) (R:=K)
local notation "ν" i:arg => X (((i : Fin 6).castAdd 2).castAdd 2)
local notation "l" i:arg => X (((i : Fin 2).natAdd 6).castAdd 2)
local notation "s" i:arg => X ((i : Fin 2).natAdd 8)
local notation "D" => (pencilPolynomial P).det

private def frequencyNumerator : Poly (K) 10 :=
  let b (i : Fin 6) := J (P.b i) + ν i
  (J P.C + ∑ i : Fin 2, l i * s i) * J (D) -
    C (4:K)⁻¹ * ∑ i : Fin 6, b i * ∑ j : Fin 6, J ((pencilPolynomial P).adjugate i j) * b j

private theorem frequencyNumerator_eval (x : Vec (Alg k) 10) :
    eval x (frequencyNumerator P) =
      eval (back (m:=8) x) (pencilNumerator P (front (n:=2) (front (n:=2) x)) (back (m:=6) (front (n:=2) x))) := by
  simp only [frequencyNumerator,pencilNumerator,Matrix.mulVec,dotProduct,linForm,map_sub,map_add,
    map_mul,map_sum,eval_C,eval_X,eval_rename]
  rfl

private theorem frequencyNumerator_degree : (frequencyNumerator P).totalDegree ≤ 9 := by
  obtain ⟨deg,adj,_,_⟩ := Pencil.graphDegrees (K) P 0 0
  let b (i : Fin 6) := J (P.b i) + ν i
  have db (i : Fin 6) : (b i).totalDegree ≤ 2 := (totalDegree_add ..).trans
    (max_le ((totalDegree_rename_le ..).trans (P.bquad i).totalDegree_le) (by simp))
  have linear : (∑ i : Fin 2, l i * s i : Poly (K) 10).totalDegree ≤ 2 :=
    totalDegree_finsetSum_le (fun i _ ↦ (totalDegree_mul ..).trans (by simp))
  apply (totalDegree_sub ..).trans (max_le _ _)
  · exact (totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_add ..).trans
      (max_le ((totalDegree_rename_le ..).trans P.cubic.totalDegree_le) (linear.trans (by decide))))
      ((totalDegree_rename_le ..).trans deg))
  · apply (totalDegree_mul ..).trans
    rw [totalDegree_C,zero_add]
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul ..).trans (Nat.add_le_add (db i) (show _ ≤ 7 from ?_))
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_rename_le ..).trans (adj i j)) (db j))

/-- Complexity eleven includes ten input coordinates and the extra graph
coordinate. The field, the pencil and all eight frequencies are unrestricted. -/
theorem determinantFrequencyFamily_bounded : (determinantFrequencyFamily P).bounded 11 := by
  let h := J (D)
  let N := frequencyNumerator P
  let r (x : Vec K 10) := (determinantFrequencyFamily P).value (front (n:=2) x) (back (m:=8) x)
  have eh (x : Vec K 10) : eval x h = eval (back (m:=8) x) (D) := eval_rename ..
  have hd : h.totalDegree ≤ 6 := (totalDegree_rename_le ..).trans (Pencil.graphDegrees (K) P 0 0).1
  have rep (x : Vec K 10) (nz : eval x h ≠ 0) : r x * eval x h = eval x N := by
    rw [eh] at nz ⊢
    rw [frequencyNumerator_eval]
    exact (mul_comm ..).trans (((determinantPencil_originalGraph (k:=k) P _ _).2.2 _ nz _).mp rfl)
  let U : Chart (K) 10 := ⟨[],[h]⟩
  have eq : {x | eval x h ≠ 0} = U.carrier := by ext; simp [U,Chart.carrier]
  have cx : complexity {x | eval x h ≠ 0} 11 := by
    rw [eq]
    exact ⟨by decide,[U],by simp,by simpa [U,Chart.bounded] using hd.trans (by decide : 6 ≤ 11),by simp⟩
  change complexity {x | eval (back (m:=8) x) (D) ≠ 0} 11 ∧
    complexity (functionGraph {x | eval (back (m:=8) x) (D) ≠ 0} r) 11 ∧
    complexity (functionGraph {x | eval (back (m:=8) x) (D) ≠ 0} (fun x ↦ eval (back (m:=8) x) (D))) 11 ∧
    regOn {x | eval (back (m:=8) x) (D) ≠ 0} r ∧
    regOn {x | eval (back (m:=8) x) (D) ≠ 0} (fun x ↦ eval (back (m:=8) x) (D)) ∧ _
  simp only [←eh]
  refine ⟨cx,principalFractionGraph_complexity (by decide) (by decide) h h N r (by omega) (by omega)
    ((frequencyNumerator_degree P).trans (by decide)) (fun _ h ↦ h) rep,
    principalFractionGraph_complexity (by decide) (by decide) h 1 h _ (by omega) (by simp) (by omega)
      (by simp) (by simp),?_,?_,fun _ hx ↦ hx⟩
  · exact fun _ hx ↦ ⟨N,h,hx,fun y hy _ ↦ rep y hy⟩
  · exact fun _ _ ↦ ⟨h,1,by simp,by simp⟩

end Equations
end DimensionGrowth.RatioLeray
