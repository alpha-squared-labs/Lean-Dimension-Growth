/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneJoinMinors
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.GeometricPlaneHeights
import TauCeti.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.LinearIndependent.Fin

/-! Intersection and sum for the original maximum Plücker heights.
The archimedean constant depends only on the number of coordinates.
The geometric bound uses heights relative to the fixed ground field. -/

public noncomputable section
open Matrix Module Height
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem frameHeight_of_index {α : Type} [Fintype α] [DecidableEq α] {r : ℕ}
    (M : Matrix α (Fin n) K) (e : α ≃ Fin r) (v : Fin r → Vec K n)
    (rows : M.row = v ∘ e) (ind : LinearIndependent K v)
    (U : Submodule K (Vec K n)) (span : Submodule.span K (Set.range v) = U) :
    rowMinor M ≠ 0 ∧ planeHeight U = mulHeight (rowMinor M) := by
  obtain ⟨t,ht⟩ := some_minor_ne_zero M (rows ▸ ind.comp e e.injective)
  refine ⟨fun eq ↦ ht (congrFun eq t),?_⟩
  have base : planeHeight U = mulHeight (rowMinor (Matrix.of v)) := by
    rw [← span,planeHeight_eq_minors _ (Basis.span ind)]
    congr 1
    funext t
    apply congrArg Matrix.det
    ext i j
    exact congrFun (Basis.coe_span_apply ind i) (t j)
  let map := e.symm.arrowCongr (Equiv.refl (Fin n))
  have val (t : Fin r → Fin n) : rowMinor (Matrix.of v) t = rowMinor M (map t) := by
    have eq : (Matrix.of v).submatrix id t = (M.submatrix id (map t)).submatrix e.symm e.symm := by
      ext i j
      have h := congrFun (congrFun rows (e.symm i)) (t j)
      change M (e.symm i) (t j) = v (e (e.symm i)) (t j) at h
      change v i (t j) = M (e.symm i) (t (e (e.symm j)))
      simpa only [Equiv.apply_symm_apply] using h.symm
    exact (congrArg Matrix.det eq).trans (det_submatrix_equiv_self e.symm _)
  rw [base,show rowMinor (Matrix.of v) = rowMinor M ∘ map from funext val,mulHeight_comp_equiv]

/-- Relative-height form over any number field, including zero spaces
and nested planes. The archimedean cost is uniform before taking any
finite extension of the ground field. -/
theorem planeHeight_inf_mul_sup (U V : Submodule K (Vec K n)) :
    planeHeight (U ⊓ V) * planeHeight (U ⊔ V) ≤
      ((2*n).factorial:ℝ)^finrank ℚ K * (planeHeight U * planeHeight V) := by
  classical
  obtain ⟨p,q,r,x,y,z,ind,infSpan,uSpan,vSpan,supSpan⟩ := U.exists_linearIndependent_span_inf_sup V
  let X := Matrix.of x
  let Y := Matrix.of y
  let Z := Matrix.of z
  let A := fromRows X Y
  let B := fromRows X Z
  let S := fromRows X (fromRows Y Z)
  let eS : Fin p ⊕ Fin q ⊕ Fin r ≃ Fin (p+(q+r)) :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  have xy := ind.fin_append_left_append
  have xz := ind.fin_append_right_append
  obtain ⟨nx,hi⟩ := frameHeight_of_index X (Equiv.refl _) x rfl
    (TauCeti.linearIndependent_fin_append.mp ind).1 _ infSpan
  obtain ⟨na,ha⟩ := frameHeight_of_index A finSumFinEquiv (Fin.append x y)
    (by funext i; cases i <;> simp [A,X,Y] <;> rfl) xy _ uSpan
  obtain ⟨nb,hb⟩ := frameHeight_of_index B finSumFinEquiv (Fin.append x z)
    (by funext i; cases i <;> simp [B,X,Z] <;> rfl) xz _ vSpan
  obtain ⟨ns,hs⟩ := frameHeight_of_index S eS (Fin.append x (Fin.append y z))
    (by funext i; rcases i with a | (b | c) <;> simp [S,X,Y,Z,eS] <;> rfl) ind _ supSpan
  let M := fromBlocks A A B (0 : Matrix (Fin p ⊕ Fin r) (Fin n) K)
  let J := ((Fin p ⊕ Fin q ⊕ Fin r) → Fin n) × (Fin p → Fin n)
  choose col coeff using fun t : J ↦ sumInf_minor_of_joinFrame X Y Z t.1 t.2
  have cut : mulHeight (rowMinor S) * mulHeight (rowMinor X) ≤ mulHeight (rowMinor M) := by
    rw [← mulHeight_fun_mul_eq ns nx]
    change mulHeight (fun t : J ↦ rowMinor S t.1 * rowMinor X t.2) ≤ _
    rw [show (fun t : J ↦ rowMinor S t.1 * rowMinor X t.2) = rowMinor M ∘ col
      from funext (fun t ↦ (coeff t).symm)]
    exact mulHeight_comp_le _ _
  have dim {a : ℕ} {v : Fin a → Vec K n} (indep : LinearIndependent K v) : a ≤ n := by
    simpa only [finrank_span_eq_card indep,Fintype.card_fin,finrank_fin_fun] using
      Submodule.finrank_le (Submodule.span K (Set.range v))
  have size : Fintype.card ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin r)) ≤ 2*n := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    have a := dim xy
    have b := dim xz
    omega
  rw [hi,hs,ha,hb,mul_comm (mulHeight (rowMinor X))]
  exact (cut.trans (joinFrame_height A B na nb)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.factorial_le size)) _) (mul_nonneg (mulHeight_pos _).le (mulHeight_pos _).le))

/-- Extending the ground field commutes with the sum of two planes. -/
theorem planeFieldExtension_sup {k L : Type} [Field k] [Field L] [Algebra k L]
    (U V : Submodule k (Vec k n)) :
    planeFieldExtension L (U ⊔ V) = planeFieldExtension L U ⊔ planeFieldExtension L V := by
  have gc : GaloisConnection (planeFieldExtension (k := k) (n := n) L) (planeFieldPoints k) := by
    intro P W
    rw [planeFieldExtension,Submodule.span_le]
    exact ⟨fun h x hx ↦ h ⟨x,hx,rfl⟩,fun h _ ⟨x,hx,e⟩ ↦ e ▸ h hx⟩
  exact gc.l_sup

/-- The ground-field-normalized maximum Plücker heights of two geometric
subspaces satisfy the same product inequality, including when their
individual fields of definition vary with the pair. -/
theorem geometricPlaneHeight_inf_mul_sup (U V : Submodule (Alg K) (Vec (Alg K) n)) :
    geometricPlaneHeight K (U ⊓ V) * geometricPlaneHeight K (U ⊔ V) ≤
      ((2*n).factorial:ℝ)^finrank ℚ K * (geometricPlaneHeight K U * geometricPlaneHeight K V) := by
  obtain ⟨E,fd,_,_,models⟩ := commonField_geometricPlanes K
    (fun t : Fin 4 ↦ ![U,V,U ⊓ V,U ⊔ V] t) (fun _ : Empty ↦ 0)
  let _ : FiniteDimensional K E := fd
  let _ : NumberField E := NumberField.of_module_finite K E
  let U₀ := planeFieldPoints E U
  let V₀ := planeFieldPoints E V
  have ue : planeFieldExtension (Alg K) U₀ = U := models 0
  have ve : planeFieldExtension (Alg K) V₀ = V := models 1
  have ie : planeFieldPoints E (U ⊓ V) = U₀ ⊓ V₀ := rfl
  have se : planeFieldPoints E (U ⊔ V) = U₀ ⊔ V₀ := by
    rw [← ue,← ve,← planeFieldExtension_sup,planeFieldPoints_extension]
  rw [geometricPlaneHeight_eq (U ⊓ V) E (models 2),geometricPlaneHeight_eq (U ⊔ V) E (models 3),
    geometricPlaneHeight_eq _ E ue,geometricPlaneHeight_eq _ E ve]
  dsimp only [planeHeightInField]
  rw [ie,se]
  let c : ℝ := (2*n).factorial
  have positive (W : Submodule E (Vec E n)) : 0 ≤ planeHeight W := (mulHeight_pos _).le
  have cp : 0 ≤ c := Nat.cast_nonneg _
  have base : (c^finrank ℚ E)^((finrank K E:ℝ)⁻¹) = c^finrank ℚ K := by
    rw [← finrank_mul_finrank ℚ K E,pow_mul,Real.pow_rpow_inv_natCast (pow_nonneg cp _) finrank_pos.ne']
  have bound := Real.rpow_le_rpow (mul_nonneg (positive _) (positive _)) (planeHeight_inf_mul_sup U₀ V₀)
    (inv_nonneg.mpr (Nat.cast_nonneg (finrank K E) : 0 ≤ (finrank K E:ℝ)))
  change (_ * _) ^ _ ≤ (c^finrank ℚ E * (planeHeight U₀ * planeHeight V₀)) ^ _ at bound
  rwa [Real.mul_rpow (positive _) (positive _),Real.mul_rpow (pow_nonneg cp _) (mul_nonneg (positive _) (positive _)),
    Real.mul_rpow (positive _) (positive _),base] at bound

/-- For two conjugate planes whose intersection and sum have descended,
the right hand side involves just the square of either geometric height. -/
theorem conjugatePlanes_inf_mul_sup (U V : Submodule (Alg K) (Vec (Alg K) n))
    (I D : Submodule K (Vec K n)) (infimum : baseSpace I = U ⊓ V) (sum : baseSpace D = U ⊔ V)
    (σ : Alg K ≃ₐ[K] Alg K)
    (image : extendVec (n := n) σ.toRingHom '' (U : Set _) = (V : Set _)) :
    planeHeight I * planeHeight D ≤ ((2*n).factorial:ℝ)^finrank ℚ K * geometricPlaneHeight K U^2 := by
  have bound := geometricPlaneHeight_inf_mul_sup U V
  rwa [← infimum,← sum,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace,
    ← geometricPlaneHeight_conjugate σ U V image,← sq] at bound

end DimensionGrowth
