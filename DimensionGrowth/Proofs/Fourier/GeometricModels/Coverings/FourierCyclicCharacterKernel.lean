/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierCyclicCharacterRetract
import all DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierCyclicCharacterRetract

/-! A cyclic character kernel admits its normalized splitting in the source
category. Compact cohomology therefore carries this kernel to the corresponding
eigenspace without any exactness requirement on the cohomology functor. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v w u
variable {S : Type u} [Field S] {C : Type*} [Category.{v} C] [Preadditive C] [Linear S C]
    {Y : C} (T : CategoryTheory.End Y) (root : Sˣ) (m : ℕ)
local notation "U₀" => (((root⁻¹ : Sˣ) : S) • T)
local notation "N₀" => (∑ i ∈ Finset.range m, (U₀)^i)
local notation "P₀" => cyclicCharacterProjector T root m
local notation "diff" => (T.asHom - (root:S) • 𝟙 Y)

private theorem projector_formula : P₀ = (m:S)⁻¹ • (N₀).asHom := by
  simp only [cyclicCharacterProjector,CategoryTheory.End.sum_asHom,smul_pow,CategoryTheory.End.smul_asHom]

/-- The explicit sum to compare with a geometric character projector. -/
theorem cyclicCharacterProjector_expand : P₀ =
    (m:S)⁻¹ • ∑ i ∈ Finset.range m, ((root⁻¹ : Sˣ) : S)^i • (T^i).asHom := by
  rw [projector_formula]
  simp only [CategoryTheory.End.sum_asHom,smul_pow,CategoryTheory.End.smul_asHom]

private theorem projector_condition (rootPow : root^m = 1) (period : T^m = 1) :
    P₀ ≫ diff = 0 := by
  have periodic : (U₀)^m = 1 := by
    simp only [smul_pow,period,←Units.val_pow_eq_pow_val,inv_pow,rootPow,inv_one,Units.val_one,one_smul]
  have fixed : (U₀) * N₀ = N₀ := by
    have h := mul_geom_sum (U₀) m
    rwa [periodic,sub_self,sub_mul,one_mul,sub_eq_zero] at h
  have eval : T * N₀ = (root:S) • N₀ := by
    rw [smul_mul_assoc] at fixed
    simpa only [smul_smul,Units.mul_inv,one_smul] using congrArg (fun a ↦ (root:S) • a) fixed
  rw [projector_formula,Linear.smul_comp,Preadditive.comp_sub,Linear.comp_smul,Category.comp_id,
    ←CategoryTheory.End.mul_asHom,eval,CategoryTheory.End.smul_asHom,sub_self,smul_zero]

private theorem comp_projector {A : C} (u : A ⟶ Y) (van : u ≫ diff = 0) (hm : (m:S) ≠ 0) :
    u ≫ P₀ = u := by
  have eig : u ≫ T.asHom = (root:S) • u := by
    rwa [Preadditive.comp_sub,Linear.comp_smul,Category.comp_id,sub_eq_zero] at van
  have fixed : u ≫ (U₀).asHom = u := by
    rw [CategoryTheory.End.smul_asHom,Linear.comp_smul,eig,smul_smul,Units.inv_mul,one_smul]
  have powFix (i : ℕ) : u ≫ ((U₀)^i).asHom = u := by
    induction i with
    | zero => simp only [pow_zero,CategoryTheory.End.one_asHom,Category.comp_id]
    | succ i ih => rw [pow_succ,CategoryTheory.End.mul_asHom,←Category.assoc,fixed,ih]
  rw [projector_formula,Linear.comp_smul,CategoryTheory.End.sum_asHom,Preadditive.comp_sum]
  simp only [powFix,Finset.sum_const,Finset.card_range,←Nat.cast_smul_eq_nsmul S,smul_smul,inv_mul_cancel₀ hm,one_smul]

variable (hm : (m:S) ≠ 0) (rootPow : root^m = 1) (period : T^m = 1) [HasKernel (T.asHom - (root:S) • 𝟙 Y)]
include hm rootPow period

/-- The canonical kernel of the cyclic character equation splits off by
averaging. The section is the actual kernel inclusion. -/
def cyclicCharacterKernelRetract : Retract (kernel (show Y ⟶ Y from diff)) Y where
  i := kernel.ι diff
  r := kernel.lift diff (P₀) (projector_condition T root m rootPow period)
  retract := by
    apply (cancel_mono (kernel.ι diff)).mp
    rw [Category.assoc,kernel.lift_ι,Category.id_comp]
    exact comp_projector T root m _ (kernel.condition _) hm

/-- The composite on the ambient object recovers the explicit projector. -/
theorem cyclicCharacterKernel_projector :
    (cyclicCharacterKernelRetract T root m hm rootPow period).r ≫
      (cyclicCharacterKernelRetract T root m hm rootPow period).i = P₀ :=
  kernel.lift_ι _ _ _

/-- All linear module-valued realizations carry this kernel to the
eigenspace of the realized generator. -/
def cyclicCharacterKernelEquiv (F : C ⥤ ModuleCat.{w} S) [F.Additive] [F.Linear S] :
    F.obj (kernel (show Y ⟶ Y from diff)) ≃ₗ[S] Module.End.eigenspace (F.map T.asHom).hom (root:S) :=
  cyclicCharacterRetractEquiv (cyclicCharacterKernelRetract T root m hm rootPow period)
    T root m hm rootPow period (cyclicCharacterKernel_projector T root m hm rootPow period) F

section Compact
omit hm rootPow period
open EtaleLinearHom
variable {k : Type} [Field k] {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    {V : ModSheaf U k} (g : CategoryTheory.End V) (a : kˣ) (n : ℕ)
    (hn : (n:k) ≠ 0) (ha : a^n = 1) (hg : g^n = 1)
include hn ha hg
local notation "Hc" d:arg => fourierCompactModuleFunctor j k d

/-- The full compact cohomology eigenspace comparison for the canonical
sheaf kernel, over the original coefficient field in any degree. -/
def cyclicCharacterKernelCompactEquiv (d : ℕ) :
    (Hc d).obj (kernel (show V ⟶ V from g.asHom - (a:k) • 𝟙 V)) ≃ₗ[k] Module.End.eigenspace ((Hc d).map g.asHom).hom (a:k) := by
  let := compactModuleFunctor_linear j k d
  exact cyclicCharacterKernelEquiv g a n hn ha hg (Hc d)

end Compact
end DimensionGrowth.Fourier
