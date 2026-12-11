/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LevelCoinvariantsLimit

/-! Finite quotients of integral coinvariants and kernels of surjective transitions. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Representation
universe u
namespace Stacks.EtaleCohomology
variable (ℓ : ℕ) [Fact ℓ.Prime]
section Quotient

variable {Γ : Type*} [Group Γ] (H : Subgroup Γ) [H.Normal] {r : ℕ} (ρ : Γ →* GL (Fin r) ℤ_[ℓ])

/-- Reduction of the lifted coinvariants `(ℤ_ℓ^r)_H` to the level coinvariants
`((ℤ/ℓ^{n+1})^r)_H`, as a `ℤ_ℓ`-linear map into the restriction of scalars. -/
def integralCoinvariantsLevelMap (n : ℕ) :
    (integralCoinvariantsModule.{u + 1} H ρ : ModuleCat.{u + 1} ℤ_[ℓ]) →ₗ[ℤ_[ℓ]]
      (ModuleCat.restrictScalars.{u + 1} (PadicInt.toZModPow (n + 1))).obj
        (ModuleCat.of (ZMod (ℓ ^ (n + 1))) (ULift.{u + 1} (levelCoinvariants H ρ (n + 1)))) where
  toFun x := ULift.up (integralCoinvariantsReduction H ρ (n + 1) x.down)
  map_add' x y := ULift.ext (map_add (integralCoinvariantsReduction H ρ (n + 1)) x.down y.down)
  map_smul' c x := ULift.ext
    (LinearMap.map_smulₛₗ (integralCoinvariantsReduction H ρ (n + 1)) c x.down)

omit [H.Normal] in
/-- `integralCoinvariantsLevelMap` is the reduction `integralCoinvariantsReduction` on
underlying elements. -/
theorem integralCoinvariantsLevelMap_apply (n : ℕ) (x : integralCoinvariantsModule.{u + 1} H ρ) :
    (integralCoinvariantsLevelMap ℓ H ρ n x).down =
      integralCoinvariantsReduction H ρ (n + 1) x.down :=
  rfl

omit [H.Normal] in
open Pointwise in
/-- The kernel of `integralCoinvariantsLevelMap` is `ℓ^{n+1} (ℤ_ℓ^r)_H`. -/
theorem ker_integralCoinvariantsLevelMap (n : ℕ) :
    LinearMap.ker (integralCoinvariantsLevelMap ℓ H ρ n) =
      padicIdeal ℓ ^ (n + 1) • (⊤ : Submodule ℤ_[ℓ] (integralCoinvariantsModule.{u + 1} H ρ)) := by
  let eU : ULift.{u + 1} (integralCoinvariants H ρ) ≃ₗ[ℤ_[ℓ]] integralCoinvariants H ρ :=
    ULift.moduleEquiv
  have : LinearMap.ker (integralCoinvariantsLevelMap ℓ H ρ n) =
      (LinearMap.ker (integralCoinvariantsReduction H ρ (n + 1))).comap eU.toLinearMap :=
    Submodule.ext fun x => ⟨fun h => congrArg ULift.down h, fun h => ULift.ext h⟩
  rw [this, ker_integralCoinvariantsReduction', Submodule.comap_equiv_eq_map_symm,
    Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]

omit [H.Normal] in
/-- `integralCoinvariantsLevelMap` is surjective. -/
theorem surjective_integralCoinvariantsLevelMap (n : ℕ) :
    Function.Surjective (integralCoinvariantsLevelMap ℓ H ρ n) := fun y => by
  obtain ⟨x, hx⟩ := surjective_integralCoinvariantsReduction H ρ (n + 1) y.down
  exact ⟨ULift.up x, ULift.ext hx⟩

/-- **`(ℤ_ℓ^r)_H / ℓ^{n+1} ≅ ((ℤ/ℓ^{n+1})^r)_H`.** -/
def integralCoinvariantsQuotientEquiv (n : ℕ) :
    (padicQuotientTower (integralCoinvariantsModule.{u + 1} H ρ : ModuleCat.{u + 1} ℤ_[ℓ])).obj
        (op n) ≃ₗ[ℤ_[ℓ]]
      (ModuleCat.restrictScalars.{u + 1} (PadicInt.toZModPow (n + 1))).obj
        (ModuleCat.of (ZMod (ℓ ^ (n + 1))) (ULift.{u + 1} (levelCoinvariants H ρ (n + 1)))) :=
  (Submodule.quotEquivOfEq _ _ (ker_integralCoinvariantsLevelMap ℓ H ρ n).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (surjective_integralCoinvariantsLevelMap ℓ H ρ n))

omit [H.Normal] in
/-- `integralCoinvariantsQuotientEquiv` sends the class of `x` to the reduction of `x`. -/
theorem integralCoinvariantsQuotientEquiv_mk (n : ℕ) (x : integralCoinvariantsModule.{u + 1} H ρ) :
    (integralCoinvariantsQuotientEquiv ℓ H ρ n (Submodule.Quotient.mk x)).down =
      integralCoinvariantsReduction H ρ (n + 1) x.down :=
  rfl

variable (φ : Γ) (c : ℕ)

/-- The quotient isomorphism carries `c · ρ(φ)` to `c · ρ(φ)`. -/
theorem integralCoinvariantsQuotientEquiv_end (n : ℕ)
    (x : (padicQuotientTower (integralCoinvariantsModule.{u + 1} H ρ :
      ModuleCat.{u + 1} ℤ_[ℓ])).obj (op n)) :
    (integralCoinvariantsQuotientEquiv ℓ H ρ n
        (((padicQuotientTowerMap (integralCoinvariantsModuleEnd H ρ φ (c : ℤ_[ℓ]))).app
          (op n)).hom x)).down =
      (c : ZMod (ℓ ^ (n + 1))) • levelCoinvariantsFrobenius H ρ φ (n + 1)
        (integralCoinvariantsQuotientEquiv ℓ H ρ n x).down := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change integralCoinvariantsReduction H ρ (n + 1)
      ((c : ℤ_[ℓ]) • coinvariantsFrobenius H ρ φ y.down) = _
  rw [LinearMap.map_smulₛₗ, integralCoinvariantsReduction_coinvariantsFrobenius, map_natCast]
  rfl

end Quotient

open Pointwise in
/-- **The kernel of a transition map of the levels is `ℓ^{n+1}`**: when the transitions are onto
and every level is isomorphic to the corresponding quotient of a finite `ℤ_ℓ`-module `M`, the
kernel of the transition `Sₙ₊₁ → Sₙ` is `ℓ^{n+1} Sₙ₊₁`. -/
theorem ker_map_eq_of_levelIsoSet (M : ModuleCat.{u + 1} ℤ_[ℓ]) [Module.Finite ℤ_[ℓ] M] (ψ : M ⟶ M)
    (S : ℕᵒᵖ ⥤ ModuleCat.{u + 1} ℤ_[ℓ]) (σ : S ⟶ S)
    (hsurj : ∀ n, Function.Surjective (S.map (homOfLE (Nat.le_add_right n 1)).op).hom)
    (hlev : ∀ n, Nonempty (levelIsoSet M S σ ψ n)) (n : ℕ) :
    LinearMap.ker (S.map (homOfLE (Nat.le_add_right n 1)).op).hom =
      padicIdeal ℓ ^ (n + 1) • (⊤ : Submodule ℤ_[ℓ] (S.obj (op (n + 1)))) := by
  classical
  let t := (S.map (homOfLE (Nat.le_add_right n 1)).op).hom
  let I := padicIdeal ℓ ^ (n + 1)
  obtain ⟨e₁⟩ := hlev (n + 1)
  obtain ⟨e₀⟩ := hlev n
  have hkill : I • (⊤ : Submodule ℤ_[ℓ] (S.obj (op (n + 1)))) ≤ LinearMap.ker t := by
    rw [Submodule.smul_le]
    intro c hc s _
    rw [LinearMap.mem_ker, map_smul]
    apply e₀.val.injective
    rw [map_smul, map_zero]
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (e₀.val (t s))
    rw [← hy]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul hc Submodule.mem_top)
  refine le_antisymm ?_ hkill
  have := finite_padicQuotientTower_obj (M := M)
  have : Finite (S.obj (op (n + 1))) := Finite.of_equiv _ e₁.val.symm.toEquiv
  have : Finite (S.obj (op n)) := Finite.of_equiv _ e₀.val.symm.toEquiv
  let tbar := (I • (⊤ : Submodule ℤ_[ℓ] (S.obj (op (n + 1))))).liftQ t hkill
  have hsurjbar : Function.Surjective tbar := fun y => by
    obtain ⟨s, rfl⟩ := hsurj n y
    exact ⟨Submodule.Quotient.mk s, rfl⟩
  have hcard : Nat.card (S.obj (op (n + 1)) ⧸ I • (⊤ : Submodule ℤ_[ℓ] (S.obj (op (n + 1))))) =
      Nat.card (S.obj (op n)) := by
    have h₁ : Nat.card (S.obj (op (n + 1)) ⧸ I • (⊤ : Submodule ℤ_[ℓ] (S.obj (op (n + 1))))) =
        Nat.card (((padicQuotientTower M).obj (op (n + 1))) ⧸
          I • (⊤ : Submodule ℤ_[ℓ] ((padicQuotientTower M).obj (op (n + 1))))) := by
      refine Nat.card_congr (Submodule.Quotient.equiv _ _ e₁.val ?_).toEquiv
      rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
    have h₂ : Nat.card (((padicQuotientTower M).obj (op (n + 1))) ⧸
          I • (⊤ : Submodule ℤ_[ℓ] ((padicQuotientTower M).obj (op (n + 1))))) =
        Nat.card ((padicQuotientTower M).obj (op n)) := by
      refine Nat.card_congr ((Submodule.quotEquivOfEq _ _
        (ker_padicQuotientTransition (M := M) n).symm).trans
        (LinearMap.quotKerEquivOfSurjective _ fun z => ?_)).toEquiv
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact ⟨Submodule.Quotient.mk y, rfl⟩
    rw [h₁, h₂]
    exact Nat.card_congr e₀.val.symm.toEquiv
  have hinj : Function.Injective tbar := by
    have : Finite (S.obj (op (n + 1)) ⧸ I • (⊤ : Submodule ℤ_[ℓ] (S.obj (op (n + 1))))) :=
      Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
    exact (Function.Surjective.bijective_of_nat_card_le hsurjbar hcard.le).1
  intro s hs
  exact (Submodule.Quotient.mk_eq_zero _).1 (hinj (by rwa [map_zero]))

end Stacks.EtaleCohomology
end
