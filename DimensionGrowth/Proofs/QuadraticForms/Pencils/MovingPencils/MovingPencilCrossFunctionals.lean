/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilCrossImage
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The mixed cross functionals of a binary moving pencil. With
trivial common kernel the functionals of two normals and a basis of
the cross quotient span the whole dual of the moving radical span. -/

public noncomputable section
open Module Matrix Submodule
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] {n e : ℕ}

/-- Fix the normal member and vary the cross column. -/
@[expose] def crossAtNormal (P : Pencil k n) (W : Submodule k (Vec k n)) (t : Vec k 2) :
    Vec k n →ₗ[k] Dual k W :=
  ((P.matrix t).mulVecLin.comp W.subtype).dualMap.comp (dotProductEquiv k (Fin n)).toLinearMap

/-- Fix a cross column and vary the normal parameter. -/
@[expose] def crossAtColumn (P : Pencil k n) (W : Submodule k (Vec k n)) (z : Vec k n) :
    Vec k 2 →ₗ[k] Dual k W where
  toFun t := P.crossAtNormal W t z
  map_add' t u := by
    ext x
    change z ⬝ᵥ (P.matrix (t+u)) *ᵥ (x:Vec k n)=z ⬝ᵥ (P.matrix t) *ᵥ x+z ⬝ᵥ (P.matrix u) *ᵥ x
    rw [show P.matrix (t+u)=P.matrix t+P.matrix u from by simpa only [one_smul] using P.matrix_combination t u 1 1,
      add_mulVec,dotProduct_add]
  map_smul' a t := by
    ext x
    change z ⬝ᵥ (P.matrix (a • t)) *ᵥ (x:Vec k n)=a • (z ⬝ᵥ (P.matrix t) *ᵥ x)
    rw [show P.matrix (a • t)=a • P.matrix t from by simpa only [zero_smul,add_zero] using P.matrix_combination t t a 0,
      smul_mulVec,dotProduct_smul]

theorem crossAtNormal_kernel (P : Pencil k n) (W A : Submodule k (Vec k n)) (t : Vec k 2)
    (image : W.map (P.matrix t).mulVecLin=A) :
    (P.crossAtNormal W t).ker=coordinateAnnihilator A := by
  ext z
  rw [mem_coordinateAnnihilator]
  constructor
  · intro hz y hy
    obtain ⟨x,hx,rfl⟩ := image.ge hy
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hz) ⟨x,hx⟩
  · intro h
    apply LinearMap.ext
    intro x
    exact h _ (image.le ⟨x,x.property,rfl⟩)

/-- Every genuine cross column pairs independently with the two
normal directions. No normal basis needs to be chosen in advance. -/
theorem crossAtColumn_injective (P : Pencil k n) (W A : Submodule k (Vec k n))
    (image : ∀ t : Vec k 2, t≠0 → W.map (P.matrix t).mulVecLin=A)
    (z : Vec k n) (out : z∉coordinateAnnihilator A) : Function.Injective (P.crossAtColumn W z) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro t ht
  by_contra nz
  exact out ((P.crossAtNormal_kernel W A t (image t nz)) ▸ (show z∈(P.crossAtNormal W t).ker from ht))

/-- If the common radical is zero, the pairings of a normal basis and
any representatives of a spanning set of the cross quotient already
span every functional on W. -/
theorem crossFunctionals_span (P : Pencil k n) (W A : Submodule k (Vec k n))
    (image : ∀ t : Vec k 2, t≠0 → W.map (P.matrix t).mulVecLin=A)
    (rad : P.commonRadical=⊥) (t : Fin 2 → Vec k 2) (indep : t 0 0*t 1 1-t 0 1*t 1 0≠0)
    (z : Fin e → Vec k n) (generate : coordinateAnnihilator A ⊔ span k (Set.range z)=⊤) :
    span k (Set.range (fun ij : Fin 2 × Fin e ↦ P.crossAtNormal W (t ij.1) (z ij.2)))=⊤ := by
  let T := span k (Set.range (fun ij : Fin 2 × Fin e ↦ P.crossAtNormal W (t ij.1) (z ij.2)))
  have annihilator : T.dualCoannihilator=⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have kill (i : Fin 2) : (P.matrix (t i)) *ᵥ (x:Vec k n)=0 := by
      let y := (P.matrix (t i)) *ᵥ (x:Vec k n)
      by_cases zero : t i=0
      · simp [zero,matrix]
      have hy : y∈A := (image _ zero).le ⟨x,x.property,rfl⟩
      let f := dotProductEquiv k (Fin n) y
      have onD : coordinateAnnihilator A ≤ f.ker := by
        intro v hv
        exact (dotProduct_comm y v).trans ((mem_coordinateAnnihilator A v).mp hv y hy)
      have onZ : span k (Set.range z) ≤ f.ker := by
        apply span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact (dotProduct_comm y (z j)).trans ((Submodule.mem_dualCoannihilator x).mp hx _
          (subset_span (Set.mem_range_self (i,j))))
      have full : ⊤ ≤ f.ker := generate ▸ sup_le onD onZ
      have fzero : f=0 := LinearMap.ker_eq_top.mp (top_unique full)
      exact (dotProductEquiv k (Fin n)).map_eq_zero_iff.mp fzero
    have root : (x:Vec k n)∈P.commonRadical := by
      rw [commonRadical,Submodule.mem_iInf]
      intro u
      obtain ⟨a,b,rfl⟩ := parameterCoordinates (t 0) (t 1) indep u
      change (P.matrix _) *ᵥ (x:Vec k n)=0
      rw [P.matrix_combination,add_mulVec,smul_mulVec,smul_mulVec,kill,kill,smul_zero,smul_zero,add_zero]
    rw [rad] at root
    exact Subtype.ext root
  change T=⊤
  rw [←Subspace.dualCoannihilator_dualAnnihilator_eq (W:=T),annihilator,Submodule.dualAnnihilator_bot]

end DimensionGrowth.Pencil
