/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetGeometricFrame

/-! A linear section of the original eight geometric frequency
coordinates. Its fibres are precisely the translates of the geometric
trace normal, also for the rational Hermitian form. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

theorem determinantCoset_dualProjection [NeZero (2:E)] (F : Poly k 8)
    (U : Vec k 8 →ₗ[k] Mat E 3) (N : Mat E 3) (model : matrixPresentation F U N)
    (nz : N≠0) (degree : finrank k E=1 ∨ finrank k E=2) :
    ∃ (φ : E →ₐ[k] Alg k) (V : Vec (Alg k) 8 →ₗ[Alg k] Mat (Alg k) 3)
      (L : Mat (Alg k) 3 →ₗ[Alg k] Vec (Alg k) 8) (R : Vec (Alg k) 8 →ₗ[Alg k] Mat (Alg k) 3),
      Function.Injective V ∧ (∀ x : Vec k 8, V (extendVec (algebraMap k (Alg k)) x)=(U x).map φ) ∧
      (∀ x, (N.map φ*V x).trace=0) ∧ (∀ w, L (R w)=w) ∧ L.ker=(Alg k) ∙ (N.map φ) ∧
      ∀ (l : Vec k 8) (A : Mat E 3), (∀ x, algebraMap k E (dot l x)=(A*U x).trace) →
        L (A.map φ)=extendVec (algebraMap k (Alg k)) l := by
  obtain ⟨φ,V,inj,base,orth,dual⟩ := determinantSection_traceTransport F U N model nz degree
  let L : Mat (Alg k) 3 →ₗ[Alg k] Vec (Alg k) 8 := {
    toFun := fun A i ↦ (A*V (Pi.single i 1)).trace
    map_add' := by intro A B; funext i; simp [add_mul]
    map_smul' := by intro c A; funext i; simp }
  have recover (l : Vec k 8) (A : Mat E 3) (trace : ∀ x,algebraMap k E (dot l x)=(A*U x).trace) :
      L (A.map φ)=extendVec (algebraMap k (Alg k)) l := by
    funext i
    have test := dual l A trace (Pi.single i 1)
    change _=extendVec (algebraMap k (Alg k)) l ⬝ᵥ Pi.single i 1 at test
    change (A.map φ*V (Pi.single i 1)).trace=_
    simpa only [dotProduct_single,mul_one] using test
  choose A _ trace using fun i : Fin 8 ↦ determinantSection_dualTrace F U N model nz degree (Pi.single i 1)
  let R := Fintype.linearCombination (Alg k) (fun i ↦ (A i).map φ)
  have axis (i : Fin 8) : L ((A i).map φ)=Pi.single i 1 := by
    rw [recover _ _ (trace i)]
    funext j
    by_cases eq : j=i <;> simp [extendVec,eq]
  have right (w : Vec (Alg k) 8) : L (R w)=w := by
    rw [show R w=∑ i, w i • (A i).map φ from rfl,map_sum]
    simp_rw [map_smul,axis]
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]
  have normal : N.map φ∈L.ker := funext fun i ↦ orth (Pi.single i 1)
  have nonzero : N.map φ≠0 := by
    intro eq
    apply nz
    ext i j
    exact φ.injective ((congrFun (congrFun eq i) j).trans φ.map_zero.symm)
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (fun w ↦ ⟨R w,right w⟩),finrank_top,finrank_fin_fun,
    Module.finrank_matrix] at dim
  have count : 8+finrank (Alg k) L.ker=9 := by simpa using dim
  have small : finrank (Alg k) L.ker≤1 := Nat.le_of_add_le_add_left
    (show 8+finrank (Alg k) L.ker≤8+1 from count.le)
  have kernel : (Alg k) ∙ (N.map φ)=L.ker := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr normal) (small.trans_eq (finrank_span_singleton nonzero).symm)
  exact ⟨φ,V,L,R,inj,base,orth,right,kernel.symm,recover⟩

end DimensionGrowth
