/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollColumnSpaces

/-! The planes of the parameter ruling, in the original ambient embedding.
A block of degree zero contributes one independent coordinate to each plane. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.ScrollBlocks

variable {k : Type} [Field k] {r n : ℕ} (a : Fin r → ℕ)
  (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k))

/-- A pair of consecutive block entries in the original coordinates. -/
def columnMap (c : Column a) : Vec k n →ₗ[k] k × k :=
  let row (j : Fin (a c.1+1)) :=
    ((LinearMap.proj j).comp (LinearMap.proj c.1)).comp L.toLinearMap
  (row c.2.castSucc).prod (row c.2.succ)

/-- The member of the ruling with base parameter `[1:b]` or `[0:1]`. -/
def rulingPlane (p : Option k) : Submodule k (Vec k n) :=
  ⨅ c : Column a, ((directionForm p).comp (columnMap a L c)).ker

theorem mem_rulingPlane (p : Option k) (x : Vec k n) :
    x∈rulingPlane a L p ↔ ∀ c, directionForm p (columnMap a L c x)=0 :=
  Submodule.mem_iInf _

def blockPlaneMap (p : Option k) : Vec k r →ₗ[k] ((i : Fin r) → Fin (a i+1) → k) where
  toFun u i j := match p with
    | some b => u i*b^j.val
    | none => if j.val=a i then u i else 0
  map_add' u v := by ext i j; cases p <;> simp [add_mul,apply_ite₂ (· + ·)]
  map_smul' s u := by ext i j; cases p <;> simp [mul_assoc,mul_ite]

/-- The block parametrization of one member of the ruling. -/
def rulingMap (p : Option k) : Vec k r →ₗ[k] Vec k n :=
  L.symm.toLinearMap.comp (blockPlaneMap a p)

theorem rulingMap_finite (b : k) (u : Vec k r) (i : Fin r) (j : Fin (a i+1)) :
    L (rulingMap a L (some b) u) i j=u i*b^j.val := by simp [rulingMap,blockPlaneMap]

theorem rulingMap_infinity (u : Vec k r) (i : Fin r) (j : Fin (a i+1)) :
    L (rulingMap a L none u) i j=if j.val=a i then u i else 0 := by simp [rulingMap,blockPlaneMap]

theorem rulingMap_injective (p : Option k) :
    Function.Injective (rulingMap a L p) := by
  intro u v eq
  have same := congrArg L eq
  cases p with
  | none =>
    funext i
    simpa [rulingMap,blockPlaneMap] using congrFun (congrFun same i) (Fin.last (a i))
  | some b =>
    funext i
    simpa [rulingMap,blockPlaneMap] using congrFun (congrFun same i) 0

theorem rulingMap_range (p : Option k) :
    (rulingMap a L p).range=rulingPlane a L p := by
  classical
  ext x
  rw [mem_rulingPlane]
  constructor
  · rintro ⟨u,rfl⟩ ⟨i,j⟩
    cases p with
    | none =>
      change L (rulingMap a L none u) i j.castSucc=0
      simp [rulingMap,blockPlaneMap,ne_of_lt j.isLt]
    | some b =>
      change L (rulingMap a L (some b) u) i j.succ-b*L (rulingMap a L (some b) u) i j.castSucc=0
      simp [rulingMap,blockPlaneMap,pow_succ]; ring
  · intro h
    cases p with
    | none =>
      refine ⟨fun i ↦ L x i (Fin.last (a i)), L.injective ?_⟩
      ext i j
      cases j using Fin.lastCases with
      | last => simp [rulingMap,blockPlaneMap]
      | cast j =>
        have e : L x i j.castSucc=0 := h ⟨i,j⟩
        simp [rulingMap,blockPlaneMap,ne_of_lt j.isLt,e]
    | some b =>
      refine ⟨fun i ↦ L x i 0,L.injective ?_⟩
      ext i j
      simp only [rulingMap,blockPlaneMap,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply,LinearMap.coe_mk,
        AddHom.coe_mk]
      induction j using Fin.induction with
      | zero => simp
      | succ j ih =>
        have e : L x i j.succ - b*L x i j.castSucc=0 := h ⟨i,j⟩
        rw [Fin.val_succ,pow_succ,←mul_assoc,←Fin.val_castSucc j,ih]
        linear_combination e * (-1)

theorem rulingPlane_finrank (p : Option k) : finrank k (rulingPlane a L p)=r := by
  rw [←rulingMap_range a L p,LinearMap.finrank_range_of_inj (rulingMap_injective a L p),finrank_fin_fun]

theorem rulingPlane_subset_parameters (p : Option k) :
    (rulingPlane a L p : Set (Vec k n))⊆scrollParameters a L := by
  rw [←rulingMap_range]
  rintro _ ⟨u,rfl⟩
  cases p with
  | some b =>
    exact ⟨1,b,u,fun i j ↦ by simp [rulingMap,blockPlaneMap]⟩
  | none =>
    refine ⟨0,1,u,fun i j ↦ ?_⟩
    by_cases e : j.val=a i
    · simp [rulingMap,blockPlaneMap,e]
    · have lt : j.val<a i := by have := j.isLt; omega
      simp [rulingMap,blockPlaneMap,e,zero_pow (Nat.sub_ne_zero_of_lt lt)]

end DimensionGrowth.ScrollBlocks
