/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.GeometricPlaneHeights
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-! Quotients over a finite field of definition from a matrix, preimages
of the coordinate axes, and the original geometric kernel. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

theorem quotientMap_frameData {k : Type} [Field k] {n r : ℕ} {H : Submodule k (Vec k n)}
    (f : H →ₗ[k] Vec k r) (sur : Function.Surjective f) :
    ∃ (B : Matrix (Fin r) (Fin n) k) (v : Fin r → Vec k n), (∀ x : H, B *ᵥ x.val = f x) ∧
      ∀ i, v i ∈ H ∧ B *ᵥ v i = Pi.single i 1 := by
  obtain ⟨T,extT⟩ := f.exists_extend
  choose z hz using fun i : Fin r ↦ sur (Pi.single i 1)
  have ext (x : H) : T.toMatrix' *ᵥ x.val = f x := (T.toMatrix'_mulVec _).trans (DFunLike.congr_fun extT x)
  exact ⟨T.toMatrix',fun i ↦ (z i).val,ext,fun i ↦ ⟨(z i).property,(ext _).trans (hz i)⟩⟩

theorem quotientMap_overField {K : Type} [Field K] {n r : ℕ} (E : IntermediateField K (Alg K))
    {H S : Submodule (Alg K) (Vec (Alg K) n)} (f : H →ₗ[Alg K] Vec (Alg K) r)
    (kernel : ∀ x : H, f x = 0 ↔ x.val ∈ S)
    (B : Matrix (Fin r) (Fin n) (Alg K)) (v : Fin r → Vec (Alg K) n)
    (ext : ∀ x : H, B *ᵥ x.val = f x) (vax : ∀ i, v i ∈ H ∧ B *ᵥ v i = Pi.single i 1)
    (bmem : ∀ i j, B i j ∈ E) (vmem : ∀ i j, v i j ∈ E) :
    ∃ f₀ : (planeFieldPoints E H) →ₗ[E] Vec E r, Function.Surjective f₀ ∧
      (∀ x : planeFieldPoints E H, f₀ x = 0 ↔ x.val ∈ planeFieldPoints E S) ∧
      ∀ x : planeFieldPoints E H, extendVec E.val.toRingHom (f₀ x) = f ⟨extendVec E.val.toRingHom x.val,x.property⟩ := by
  classical
  let φ := E.val.toRingHom
  let M := Matrix.of fun i j ↦ (⟨B i j,bmem i j⟩ : E)
  let f₀ := M.mulVecLin.comp (planeFieldPoints E H).subtype
  have mat : M.map φ = B := by ext; rfl
  have e₀ (x : planeFieldPoints E H) : extendVec φ (f₀ x) = f ⟨extendVec φ x.val,x.property⟩ := by
    calc _ = M.map φ *ᵥ (φ ∘ x.val) := funext (φ.map_mulVec M x.val)
         _ = _ := by rw [mat]; exact ext ⟨extendVec φ x.val,x.property⟩
  let v₀ (i : Fin r) : planeFieldPoints E H := ⟨fun j ↦ ⟨v i j,vmem i j⟩,(vax i).1⟩
  have ax (i : Fin r) : f₀ (v₀ i) = Pi.single i 1 := by
    funext j
    apply φ.injective
    exact (φ.map_mulVec M (v₀ i).val j).trans ((congrFun (vax i).2 j).trans (congrFun (map_coordinateAxis φ i) j).symm)
  refine ⟨f₀,?_,?_,e₀⟩
  · intro x
    refine ⟨∑ i, x i • v₀ i,?_⟩
    rw [map_sum]; simp only [map_smul,ax]
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  · intro x
    change f₀ x = 0 ↔ extendVec φ x.val ∈ S
    rw [← kernel ⟨extendVec φ x.val,x.property⟩,← e₀]
    exact ⟨fun h ↦ funext (fun j ↦ (congrArg φ (congrFun h j)).trans φ.map_zero),
      fun h ↦ funext (fun j ↦ φ.injective ((congrFun h j).trans φ.map_zero.symm))⟩

theorem binaryQuotient_frameData {k : Type} [Field k] {n : ℕ} {H : Submodule k (Vec k n)}
    (f : H →ₗ[k] Vec k 2) (sur : Function.Surjective f) :
    ∃ (B : Matrix (Fin 2) (Fin n) k) (v : Fin 2 → Vec k n), (∀ x : H, B *ᵥ x.val = f x) ∧
      ∀ i, v i ∈ H ∧ B *ᵥ v i = Pi.single i 1 := quotientMap_frameData f sur

theorem binaryQuotient_overField {K : Type} [Field K] {n : ℕ} (E : IntermediateField K (Alg K))
    {H S : Submodule (Alg K) (Vec (Alg K) n)} (f : H →ₗ[Alg K] Vec (Alg K) 2)
    (kernel : ∀ x : H, f x = 0 ↔ x.val ∈ S)
    (B : Matrix (Fin 2) (Fin n) (Alg K)) (v : Fin 2 → Vec (Alg K) n)
    (ext : ∀ x : H, B *ᵥ x.val = f x) (vax : ∀ i, v i ∈ H ∧ B *ᵥ v i = Pi.single i 1)
    (bmem : ∀ i j, B i j ∈ E) (vmem : ∀ i j, v i j ∈ E) :
    ∃ f₀ : (planeFieldPoints E H) →ₗ[E] Vec E 2, Function.Surjective f₀ ∧
      (∀ x : planeFieldPoints E H, f₀ x = 0 ↔ x.val ∈ planeFieldPoints E S) ∧
      ∀ x : planeFieldPoints E H, extendVec E.val.toRingHom (f₀ x) = f ⟨extendVec E.val.toRingHom x.val,x.property⟩ :=
  quotientMap_overField E f kernel B v ext vax bmem vmem

/-- Evaluation and all polar directions commute with a simultaneous
change of coefficient and coordinate fields. -/
theorem evalPolar_extension {K L : Type} [Field K] [Field L] {n : ℕ} (φ : K →+* L)
    (F : Poly K n) (x v : Vec K n) :
    φ (MvPolynomial.eval x (polar F v)) =
      MvPolynomial.eval (extendVec φ x) (polar (MvPolynomial.map φ F) (extendVec φ v)) := by
  have natural : MvPolynomial.map φ (polar F v) = polar (MvPolynomial.map φ F) (extendVec φ v) := by
    simp only [polar,MvPolynomial.smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,MvPolynomial.pderiv_map]
    rfl
  rw [← natural,MvPolynomial.map_eval]; rfl

end DimensionGrowth
