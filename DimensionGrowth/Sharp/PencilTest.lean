/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import Mathlib.Algebra.MvPolynomial.Funext
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedTernary
public import DimensionGrowth.Sharp.RetainedFrames
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.IrreducibleLinearSection
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import Mathlib.Tactic

/-! A plane with a nonvanishing irreducibility test detects integral sections.
For fixed values of a normal on the plane, each coordinate of a bad normal
has at most one plus the degree of the test many possibilities. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SharpPencil
variable {K : Type} [Field K] [CharZero K] {n m δ : ℕ}

theorem lift (F : Poly K n) (hom : F.IsHomogeneous δ)
    (L : Vec K m →ₗ[K] Vec K n) (A : Fin 3 → Vec K n)
    (inside : ∀ i, A i ∈ L.range) (good : geoForm δ (restricted F A)) :
    geoForm δ (linearPullback L F) := by
  choose w hw using (show ∀ i, ∃ z, L z = A i from inside)
  have eq : restricted (linearPullback L F) w = restricted F A := by
    apply MvPolynomial.funext
    intro z
    rw [restricted_eq_linearPullback,restricted_eq_linearPullback,
      eval_linearPullback,eval_linearPullback,eval_linearPullback]
    have expand {r} (Y : Fin 3 → Vec K r) : ternaryFrameMap Y z = ∑ j, z j • Y j := by
      funext l
      simp [ternaryFrameMap,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
    rw [expand,expand,map_sum]
    simp only [map_smul,hw]
  let ι := algebraMap K (Alg K)
  have h := homogeneous_linearPullback L hom
  have g := good.2
  rw [←eq,geometric,restricted_map,restricted_eq_linearPullback] at g
  exact ⟨h,irreducible_of_full_degree_section _ (h.map ι) g⟩

def bad (F : Poly K n) (δ : ℕ) (U : Submodule K (Vec K n)) : Prop :=
  ∃ (m : ℕ) (L : Vec K m →ₗ[K] Vec K n), L.range = U ∧ ¬ geoForm δ (linearPullback L F)

theorem choices (F : Poly K n) (hom : F.IsHomogeneous δ)
    (P : Poly (Alg K) (3*n)) (A : Fin 3 → Vec K n)
    (nz : eval (ternaryFrameEntries (fun i ↦ algebraMap K (Alg K) ∘ A i)) P ≠ 0)
    (test : ∀ Y : Fin 3 → Vec (Alg K) n, eval (ternaryFrameEntries Y) P ≠ 0 →
        Irreducible (restricted (geometric F) Y)) (b : Vec K 3) (j : Fin n) :
    ∃ W : Finset (Alg K), W.card ≤ P.totalDegree + 1 ∧
     ∀ a : Vec K n, (∀ i, a ⬝ᵥ A i = b i) → bad F δ (LinearMap.ker (dotProductEquiv K _ a)) →
       algebraMap K (Alg K) (a j) ∈ W := by
  classical
  let ι := algebraMap K (Alg K)
  let V (i : Fin 3) : Vec K n := (-b i) • Pi.single j 1
  let x := ternaryFrameEntries (fun i ↦ ι ∘ A i)
  let v := ternaryFrameEntries (fun i ↦ ι ∘ V i)
  let p := aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X) P
  have ev (t) : p.eval t = eval (x+t • v) P := eval_aeval_C_add_C_mul_X _ _ _ _
  have np : p ≠ 0 := by
    intro eq
    have e := ev 0
    simp only [eq,Polynomial.eval_zero,zero_smul,add_zero] at e
    exact nz (by simpa using e.symm)
  have cap : p.natDegree ≤ P.totalDegree := P.natDegree_eval₂_C_add_C_mul_X_le (RingHom.id _) x v
  refine ⟨insert 0 (p.roots.toFinset.image Inv.inv),
    (Finset.card_insert_le ..).trans (Nat.add_le_add (Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans cap))) le_rfl),?_⟩
  rintro a ha ⟨m,L,hL,fail⟩
  by_cases h : a j = 0
  · simp [h]
  let t := (a j)⁻¹
  let Y (i : Fin 3) := A i + t • V i
  have inside (i) : Y i ∈ L.range := by
    rw [hL]
    change a ⬝ᵥ (A i + t • (-b i) • Pi.single j 1) = 0
    rw [dotProduct_add,ha,dotProduct_smul,dotProduct_smul,dotProduct_single]
    simp only [smul_eq_mul,t]
    field_simp
    ring
  have root : p.eval (ι t) = 0 := by
    by_contra ne
    apply fail
    apply lift F hom L Y inside
    constructor
    · rw [restricted_eq_linearPullback]
      exact homogeneous_linearPullback _ hom
    · rw [geometric,restricted_map]
      apply test
      have e : ternaryFrameEntries (fun i ↦ ι ∘ Y i) = x + ι t • v := by
        funext l
        simp [x,v,Y,ternaryFrameEntries]
      rw [e,←ev]
      exact ne
  have hit : ι t ∈ p.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots np).mpr root)
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ι t,hit,by simp [ι,t]⟩)

end DimensionGrowth.SharpPencil
