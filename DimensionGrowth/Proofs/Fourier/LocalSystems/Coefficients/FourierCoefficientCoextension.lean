/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientDualReduction
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! A Frobenius pairing identifies extension and coextension of modules.
The formula on pure tensors uses the chosen integral functional and hence
can be used at every quotient of the original coefficient extension. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped TensorProduct ChangeOfRings
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (l : S →+ R)
    (lin : ∀ c s, l (ρ c * s) = c * l s)
local notation "L" => ModuleCat.extendScalars.{0,0,1} ρ
local notation "C" => ModuleCat.coextendScalars.{0,0,1} ρ
local notation "U" => ModuleCat.restrictScalars.{1} ρ

private def pairingUnit (M : ModuleCat.{1} R) : M ⟶ (U).obj ((C).obj M) :=
  ModuleCat.ofHom (X := M) (Y := (U).obj ((C).obj M))
    { toFun := fun m ↦ (ModuleCat.CoextendScalars.equiv ρ M).symm
        { toFun := fun s ↦ l s • m
          map_add' := fun s t ↦ by simp only [map_add,add_smul]
          map_smul' := fun r s ↦ by change l (ρ r * (show S from s)) • m = r • l s • m; rw [lin,mul_smul] }
      map_add' := fun x y ↦ LinearMap.ext (fun s ↦ smul_add (l s) x y)
      map_smul' := fun r x ↦ by
        apply LinearMap.ext
        intro s
        change l s • r • x = l ((show S from s) * ρ r) • x
        rw [mul_comm (show S from s),lin,mul_smul,smul_comm] }

private def pairingMap (M : ModuleCat.{1} R) : (L).obj M ⟶ (C).obj M :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars ρ (pairingUnit ρ l lin M)

private theorem pairingMap_tmul (M : ModuleCat.{1} R) (s t : S) (x : M) :
    (pairingMap ρ l lin M (s ⊗ₜ[R,ρ] x)) t = l (t*s) • x := rfl

variable {d : ℕ} (u v : Fin d → S)
    (left : ∀ x, ∑ i, ρ (l (x*v i)) * u i = x)
    (right : ∀ x, ∑ i, ρ (l (x*u i)) * v i = x)

include u v left right in
private theorem pairingMap_bijective (M : ModuleCat.{1} R) :
    Function.Bijective (pairingMap ρ l lin M) := by
  let : Module R S := Module.compHom S ρ
  let J (f : (C).obj M) : (L).obj M := ∑ i, (u i) ⊗ₜ[R,ρ] (f (v i))
  have jadd (f g : (C).obj M) : J (f+g) = J f + J g := by
    change ∑ i, u i ⊗ₜ[R,ρ] (f (v i) + g (v i)) = _
    simp only [TensorProduct.tmul_add,Finset.sum_add_distrib,J]
  have inv₁ : Function.LeftInverse J (pairingMap ρ l lin M) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,jadd,ha,hb]
    | tmul s x =>
      change ∑ i, u i ⊗ₜ[R,ρ] ((pairingMap ρ l lin M (s ⊗ₜ[R,ρ] x)) (v i)) = _
      simp only [pairingMap_tmul]
      calc
        _ = ∑ i, (ρ (l ((show S from s) * v i)) * u i) ⊗ₜ[R,ρ] x := by
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_comm (show S from s),← TensorProduct.smul_tmul]
          rfl
        _ = _ := by rw [← TensorProduct.sum_tmul,left]
  have inv₂ : Function.RightInverse J (pairingMap ρ l lin M) := by
    intro f
    apply ModuleCat.CoextendScalars.ext (f := ρ)
    apply LinearMap.ext
    intro t
    change (ModuleCat.CoextendScalars.equiv ρ M ((pairingMap ρ l lin M) (∑ i, u i ⊗ₜ[R,ρ] f (v i)))) t = f t
    rw [map_sum,map_sum,LinearMap.sum_apply]
    change ∑ i, (pairingMap ρ l lin M (u i ⊗ₜ[R,ρ] f (v i))) t = f t
    simp only [pairingMap_tmul]
    let g := ModuleCat.CoextendScalars.equiv ρ M f
    let g₀ : S →+ M := { toFun := fun s ↦ g s, map_zero' := g.map_zero, map_add' := fun _ _ ↦ g.map_add .. }
    calc
      _ = ∑ i, g (ρ (l ((show S from t) * u i)) * v i) := Finset.sum_congr rfl fun i _ ↦
        (g.map_smul (l ((show S from t)*u i)) (v i)).symm
      _ = _ := (map_sum g₀ _ _).symm.trans (congrArg g₀ (right t))
  exact ⟨inv₁.injective,inv₂.surjective⟩

/-- Extension and coextension of arbitrary modules for dual coordinates
and a multiplicative pairing over a commutative coefficient ring. -/
def coefficientExtensionCoextensionIso : (L) ≅ (C) := by
  have iso (M : ModuleCat.{1} R) : IsIso (pairingMap ρ l lin M) := by
    let e := LinearEquiv.ofBijective (pairingMap ρ l lin M).hom (pairingMap_bijective ρ l lin u v left right M)
    exact e.toModuleIso.isIso_hom
  refine NatIso.ofComponents (fun M ↦ asIso (pairingMap ρ l lin M)) ?_
  intro M N f
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  apply ModuleCat.CoextendScalars.ext (f := ρ)
  apply LinearMap.ext
  intro s
  change (pairingMap ρ l lin N ((1:S) ⊗ₜ[R,ρ] f x)) s = f ((pairingMap ρ l lin M ((1:S) ⊗ₜ[R,ρ] x)) s)
  rw [pairingMap_tmul,pairingMap_tmul,map_smul]

end DimensionGrowth.Fourier
