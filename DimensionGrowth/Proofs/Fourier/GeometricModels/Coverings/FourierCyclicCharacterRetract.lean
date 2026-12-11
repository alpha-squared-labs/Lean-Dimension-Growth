/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactCharacterEigenspace

/-! A cyclic character summand and its eigenspace after an arbitrary
linear realization, including compact cohomology in every degree. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w u
variable {S : Type u} [Field S] {C : Type*} [Category.{v} C] [Preadditive C] [Linear S C]

/-- The average over a cyclic group for the eigenvalue λ of its
chosen generator. -/
def cyclicCharacterProjector {Y : C} (T : CategoryTheory.End Y) (root : Sˣ) (m : ℕ) : Y ⟶ Y :=
  (m:S)⁻¹ • ∑ i ∈ Finset.range m, ((root⁻¹ : Sˣ) : S)^i • (T^i).asHom

private theorem avgRange {V : Type*} [AddCommGroup V] [Module S V] (T : Module.End S V)
    (root : Sˣ) (m : ℕ) (hm : (m:S) ≠ 0) (rootPow : root^m = 1) (hT : T^m = 1) :
    let U := ((root⁻¹ : Sˣ) : S) • T
    LinearMap.range ((m:S)⁻¹ • ∑ i ∈ Finset.range m, U^i) = T.eigenspace (root:S) := by
  let U := ((root⁻¹ : Sˣ) : S) • T
  have period : U^m = 1 := by
    simp only [U,smul_pow,hT,←Units.val_pow_eq_pow_val,inv_pow,rootPow,inv_one,Units.val_one,one_smul]
  let P : Module.End S V := ∑ i ∈ Finset.range m, U^i
  have ind : (U-1)*P = 0 := by dsimp only [P]; rw [mul_geom_sum,period,sub_self]
  have weight (x : V) : U x = x ↔ T x = (root:S) • x := by
    change ((root⁻¹ : Sˣ) : S) • T x = x ↔ T x = (root:S) • x
    constructor
    · intro hx
      have eq := congrArg (fun v : V ↦ (root:S) • v) hx
      simpa only [smul_smul,Units.mul_inv,one_smul] using eq
    · intro hx
      rw [hx,smul_smul,Units.inv_mul,one_smul]
  ext x
  rw [Module.End.mem_eigenspace_iff,←weight]
  constructor
  · rintro ⟨y,rfl⟩
    have eq := LinearMap.congr_fun ind y
    change U (P y) - P y = 0 at eq
    change U ((m:S)⁻¹ • P y) = (m:S)⁻¹ • P y
    rw [map_smul,sub_eq_zero.mp eq]
  · intro hx
    refine ⟨x,?_⟩
    have powFix (i : ℕ) : (U^i) x = x := by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ,mul_apply_eq_comp,hx,ih]
    change ((m:S)⁻¹ • ∑ i ∈ Finset.range m, U^i) x = x
    simp only [LinearMap.smul_apply,LinearMap.sum_apply,powFix,Finset.sum_const,
      Finset.card_range,←Nat.cast_smul_eq_nsmul S,smul_smul,inv_mul_cancel₀ hm,one_smul]

variable {A Y : C} (ret : Retract A Y) (T : CategoryTheory.End Y) (root : Sˣ) (m : ℕ)
    (hm : (m:S) ≠ 0) (rootPow : root^m = 1) (hT : T^m = 1)
    (proj : ret.r ≫ ret.i = cyclicCharacterProjector T root m)
    (F : C ⥤ ModuleCat.{w} S) [F.Additive] [F.Linear S]

include hm rootPow hT proj in
/-- A linear functor to modules sends the indicated character retract
isomorphically to the eigenspace for the realized generator. -/
def cyclicCharacterRetractEquiv : F.obj A ≃ₗ[S] Module.End.eigenspace (F.map T.asHom).hom (root:S) := by
  let R := ret.map F
  let L := (F.map T.asHom).hom
  let M := (ModuleCat.endRingEquiv (F.obj Y)).toMonoidHom.comp (F.mapEnd (X:=Y))
  have pow_map (i : ℕ) : (F.map (T^i).asHom).hom = L^i := M.map_pow T i
  have period : L^m = 1 := (pow_map m).symm.trans ((congrArg (fun f : CategoryTheory.End Y ↦ (F.map f.asHom).hom) hT).trans
    (by simp only [CategoryTheory.End.one_asHom,F.map_id];rfl))
  have e := congrArg (fun f : Y ⟶ Y ↦ (F.map f).hom) proj
  simp only [Functor.map_comp,ModuleCat.hom_comp,cyclicCharacterProjector,Functor.map_smul,Functor.map_sum,
    ModuleCat.hom_smul,ModuleCat.hom_sum,pow_map,←smul_pow] at e
  have split (x : F.obj A) : R.r (R.i x) = x := ConcreteCategory.congr_hom R.retract x
  have ran : LinearMap.range R.i.hom = Module.End.eigenspace (F.map T.asHom).hom (root:S) := by
    rw [←avgRange L root m hm rootPow period,←e]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨R.i x,congrArg R.i (split x)⟩
    · rintro _ ⟨y,rfl⟩
      exact ⟨R.r y,rfl⟩
  exact (LinearEquiv.ofInjective R.i.hom (Function.LeftInverse.injective split)).trans (LinearEquiv.ofEq _ _ ran)

section Compact

open EtaleLinearHom
variable {k : Type} [Field k] {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    {A Y : ModSheaf U k} (ret : Retract A Y) (T : CategoryTheory.End Y) (root : kˣ) (m : ℕ)
    (hm : (m:k) ≠ 0) (rootPow : root^m = 1) (period : T^m = 1)
    (proj : ret.r ≫ ret.i = cyclicCharacterProjector T root m)
local notation "Hc" d:arg => fourierCompactModuleFunctor j k d

/-- The compact cohomology of the original summand is its deck
eigenspace in each degree, over the same coefficient field. -/
def cyclicCharacterCompactEquiv (d : ℕ) :
    (Hc d).obj A ≃ₗ[k] Module.End.eigenspace ((Hc d).map T.asHom).hom (root:k) := by
  let := compactModuleFunctor_linear j k d
  exact cyclicCharacterRetractEquiv ret T root m hm rootPow period proj (Hc d)

end Compact
end DimensionGrowth.Fourier
