/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarGraphParameters
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarMidpointChange
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarResidueGraphRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarResidueGraphRows

/-! The projective graph chart whose first five active coordinates and
last homogenizing coordinate are pivots. Its affine part is precisely
the bounded integral graph used in the correlation. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

def fourPolarProjectiveIndex (m s : ℕ) : Fin (m+1) ⊕ Fin s ≃ Fin ((m+s)+1) where
  toFun := Sum.elim (Fin.lastCases (Fin.last (m+s)) (fun i : Fin m ↦ (i.castAdd s).castSucc))
    (fun j : Fin s ↦ (j.natAdd m).castSucc)
  invFun := Fin.lastCases (Sum.inl (Fin.last m)) (Fin.addCases (fun i ↦ Sum.inl i.castSucc) Sum.inr)
  left_inv x := by
    cases x with
    | inl i => cases i using Fin.lastCases <;> simp [-Fin.natAdd_eq_addNat]
    | inr i => simp only [Sum.elim_inr,Fin.lastCases_castSucc,Fin.addCases_right]
  right_inv i := by
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      cases i using Fin.addCases with
      | left j => simp [-Fin.natAdd_eq_addNat]
      | right j => simp only [Fin.lastCases_castSucc,Fin.addCases_right,Sum.elim_inr]

theorem fourPolarProjectiveIndex_head {m s : ℕ} (i : Fin m) :
    fourPolarProjectiveIndex m s (.inl i.castSucc)=(i.castAdd s).castSucc := by simp [fourPolarProjectiveIndex]
theorem fourPolarProjectiveIndex_time {m s : ℕ} :
    fourPolarProjectiveIndex m s (.inl (Fin.last m))=Fin.last (m+s) := by simp [fourPolarProjectiveIndex]
theorem fourPolarProjectiveIndex_tail {m s : ℕ} (j : Fin s) :
    fourPolarProjectiveIndex m s (.inr j)=(j.natAdd m).castSucc := rfl

theorem fourPolar_projectiveGraphValue {k : Type} [Field k] {m s : ℕ} (u : Vec k (m*s)) (z : Vec k s)
    (x : Vec k m) (t : k) :
    chartSectionMap (fourPolarProjectiveIndex m s) (polarGraphWithOffset u z) (Fin.snoc x t)=
      Fin.snoc (Fin.append x (t • z+x ᵥ* entryMatrix u)) t := by
  let e := fourPolarProjectiveIndex m s
  let W := polarGraphWithOffset u z
  have head (j : Fin (m+1)) : chartSectionMap e W (Fin.snoc x t) (e (.inl j))=Fin.snoc (α:=fun _ : Fin (m+1) ↦ k) x t j := by
    simp [chartSectionMap,chartVector]
  have tail (j : Fin s) : chartSectionMap e W (Fin.snoc x t) (e (.inr j))=t*z j+(x ᵥ* entryMatrix u) j := by
    simp only [chartSectionMap,chartVector,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,Equiv.symm_apply_apply,
      Sum.elim_inr,Matrix.vecMul,dotProduct,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,entryMatrix,
      Matrix.of_apply,W,(polarGraphWithOffset_entries ..).1,(polarGraphWithOffset_entries ..).2]
    exact add_comm .. 
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl j =>
    rw [head]
    cases j using Fin.lastCases with
    | last => rw [show e (.inl (Fin.last m))=_ from fourPolarProjectiveIndex_time];simp
    | cast j => rw [show e (.inl j.castSucc)=_ from fourPolarProjectiveIndex_head j];simp [-Fin.natAdd_eq_addNat]
  | inr j =>
    rw [tail,fourPolarProjectiveIndex_tail,Fin.snoc_castSucc,Fin.append_right]
    rfl

/-- Any choice of pivot coordinates commutes with extension of the
coefficient field, including the last homogeneous pivot of the midpoint pair. -/
theorem fourPolar_projectiveGraphMap {k E : Type} [Field k] [Field E] {m s n : ℕ} (φ : k →+* E)
    (e : Fin m ⊕ Fin s ≃ Fin n) (W : Vec k (m*s)) (F : Poly k n) :
    map φ (linearPullback (chartSectionMap e W) F)=linearPullback (chartSectionMap e (φ ∘ W)) (map φ F) := by
  rw [linearPullback_baseChange]
  apply congrArg (fun L : Vec E m →ₗ[E] Vec E n ↦ linearPullback L (map φ F))
  apply LinearMap.toMatrix'.injective
  rw [Matrix.toMatrix'_mulVecLin]
  ext i j
  change φ (chartSectionMap e W (Pi.single j 1) i)=chartSectionMap e (φ ∘ W) (Pi.single j 1) i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i with
  | inl i => simp [chartSectionMap,chartVector,Pi.single_apply,apply_ite φ]
  | inr i => simp [chartSectionMap,chartVector,entryMatrix]

end DimensionGrowth
