/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarChartFibres
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Separate the linear graph direction from the affine offset in a
projective graph. A bounded integer direction survives the first open
test while the second test remains a nonzero polynomial in the offset. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

/-- The first m rows of the projective graph matrix are its direction;
the last row multiplies the homogenizing variable. -/
def polarGraphWithOffset {α : Type*} {m s : ℕ} (u : Vec α (m*s)) (z : Vec α s) : Vec α ((m+1)*s) :=
  fun j ↦ (Fin.snoc (α:=fun _ : Fin (m+1) ↦ α) (fun i ↦ u (finProdFinEquiv (i,(finProdFinEquiv.symm j).2)))
    (z (finProdFinEquiv.symm j).2)) (finProdFinEquiv.symm j).1

private def directionEntry {m s : ℕ} (j : Fin (m*s)) : Fin ((m+1)*s) :=
  finProdFinEquiv ((finProdFinEquiv.symm j).1.castSucc,(finProdFinEquiv.symm j).2)

private theorem directionEntry_injective {m s : ℕ} : Function.Injective (directionEntry (m:=m) (s:=s)) := by
  intro i j h
  have pair := finProdFinEquiv.injective h
  apply finProdFinEquiv.symm.injective
  apply Prod.ext
  · exact Fin.castSucc_injective _ (congrArg Prod.fst pair)
  · exact congrArg (Prod.snd : (Fin (m+1) × Fin s) → Fin s) pair

theorem polarGraphWithOffset_entries {α : Type*} {m s : ℕ} (u : Vec α (m*s)) (z : Vec α s) :
    (∀ i j, polarGraphWithOffset u z (finProdFinEquiv (i.castSucc,j)) = u (finProdFinEquiv (i,j))) ∧
      (∀ j,polarGraphWithOffset u z (finProdFinEquiv (Fin.last m,j))=z j) := by
  constructor <;> intros <;> simp [polarGraphWithOffset]

/-- The direction has entries from a grid of side length a+b+1 in the
prime subfield. The frozen affine test still has degree at most b. -/
theorem fourPolar_selectDirectionOffset {k : Type*} [Field k] {m s a b : ℕ}
    (H : Poly k (m*s)) (P : Poly k ((m+1)*s)) (nh : H≠0) (np : P≠0)
    (dh : H.totalDegree≤a) (dp : P.totalDegree≤b) (large : a+b<ringChar k) :
    ∃ u : Fin (m*s) → Fin (a+b+1),
      eval (fun i ↦ ((u i).val:k)) H≠0 ∧
      ∃ E : Poly k s, E≠0 ∧ E.totalDegree≤b ∧
        ∀ z,eval z E=eval (polarGraphWithOffset (fun i ↦ ((u i).val:k)) z) P := by
  let ι := directionEntry (m:=m) (s:=s)
  have nh' : rename ι H≠0 := (map_ne_zero_iff _ (rename_injective _ directionEntry_injective)).mpr nh
  obtain ⟨w,hit⟩ := positiveChar_boundedPolynomialValue ((rename ι H)*P) (mul_ne_zero nh' np)
    ((totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_rename_le ..).trans dh) dp)) large
  rw [map_mul,mul_ne_zero_iff,eval_rename] at hit
  let u := w ∘ ι
  let B (i : Fin (m*s)) := ((u i).val:k)
  let coeff := polarGraphWithOffset (fun i ↦ C (B i)) (X : Fin s → Poly k s)
  let E := aeval coeff P
  have degree : E.totalDegree≤b := by
    apply (totalDegree_aeval_le (D:=1) P ?_).trans ((mul_one _).le.trans dp)
    intro i _
    obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective i
    cases j using Fin.lastCases <;> simp [coeff,polarGraphWithOffset]
  have evalE (z : Vec k s) : eval z E=eval (polarGraphWithOffset B z) P := by
    change aeval (R:=k) z (aeval coeff P)=_
    rw [comp_aeval_apply,MvPolynomial.aeval_eq_eval]
    apply congrArg (fun w ↦ eval w P)
    funext i
    obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective i
    cases j using Fin.lastCases <;> simp [coeff,polarGraphWithOffset]
  let z₀ (j : Fin s) := ((w (finProdFinEquiv (Fin.last m,j))).val:k)
  have same : polarGraphWithOffset B z₀=fun i ↦ ((w i).val:k) := by
    funext i
    obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective i
    cases j using Fin.lastCases with
    | last => rw [(polarGraphWithOffset_entries ..).2]
    | cast i =>
      rw [(polarGraphWithOffset_entries ..).1]
      change ((w (directionEntry (finProdFinEquiv (i,l)))).val:k)=_
      simp only [directionEntry,Equiv.symm_apply_apply]
  refine ⟨u,hit.1,E,?_,degree,evalE⟩
  intro zero
  apply hit.2
  rw [←same,←evalE,zero,map_zero]

end DimensionGrowth
