/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderLevelTensor
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleSemilinearBaseChange

/-! A cyclic universal level changes to the corresponding level of the
character order. The comparison identifies the adjoint of any semilinear
map carrying the unit generator to the unit generator. -/
@[expose] public noncomputable section
open CategoryTheory
open scoped TensorProduct ChangeOfRings
namespace DimensionGrowth.BettiPhaseGraph
open EtaleLinearHom EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ" => Integral k
local notation "O" => ↥(characterOrder ι ψ)
local notation "π" => (characterOrderMap ι ψ).toRingHom
local instance (n : ℕ) : Algebra (Integral k) (Level k n) := (modPow k n).toAlgebra

theorem orderCyclic_baseChange (n : ℕ) {M : ModuleCat.{0} (Λ)} {N : ModuleCat.{0} (O)}
    (a : M ≃ₗ[Λ] Level k n) (b : N ≃ₗ[O] characterOrderLevel ι ψ n)
    (v : M ⟶ (ModuleCat.restrictScalars (π)).obj N) (unit : b (v (a.symm 1)) = 1) :
    IsIso (extendModuleMap (π) v) := by
  let e := ((extendScalarsTensor (Λ) (O) M).trans (a.baseChange (Λ) (O) _ _)).trans
    ((orderLevelTensorEquiv ι ψ n).symm.trans b.symm)
  let x := a.symm 1
  have start : e ((1:O) ⊗ₜ[Λ,π] x) = b.symm 1 := by
    change b.symm ((orderLevelTensorEquiv ι ψ n).symm (a.baseChange (Λ) (O) _ _ ((1:O) ⊗ₜ[Λ] x))) = _
    rw [LinearEquiv.baseChange_tmul,show a x = 1 from a.apply_symm_apply _,← orderLevelTensorEquiv_mk]
    simp
  let adj := ModuleCat.extendRestrictScalarsAdj.{0,0,0} (π)
  let u := adj.homEquiv M N e.toModuleIso.hom
  have ug : u x = b.symm 1 := start
  have eq : v = u := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    obtain ⟨c,hc⟩ := FixedSquareEllipticOpen.modPow_surjective (k := k) n (a t)
    have repr : c • x = t := a.injective ((a.map_smul c x).trans (by
      change modPow k n c * a x = a t
      rw [show a x = 1 from a.apply_symm_apply _,mul_one,hc]))
    rw [← repr,v.hom.map_smul,u.hom.map_smul]
    exact congrArg (c • ·) (((b.eq_symm_apply).mpr unit).trans ug.symm)
  have same : extendModuleMap (π) v = e.toModuleIso.hom := (adj.homEquiv M N).injective
    (((adj.homEquiv M N).apply_symm_apply v).trans eq)
  rw [same]
  infer_instance

end DimensionGrowth.BettiPhaseGraph
