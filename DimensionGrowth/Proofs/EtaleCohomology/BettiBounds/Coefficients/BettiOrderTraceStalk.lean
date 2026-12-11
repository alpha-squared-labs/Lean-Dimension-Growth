/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTraceDiagram
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderCyclicBaseChange

/-! The adjoint of the arithmetic comparison is an isomorphism over the
character order, even though both finite sheaves are restricted to their
integral coefficient rings before applying the adjunction. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace DimensionGrowth.BettiPhaseGraph
open EtaleLinearHom EtaleCompactSections EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] {A : Type} [CommRing A] [Nontrivial A] [Algebra L A] (r : A)
local notation "O" => ↥(characterOrder ι ψ)
local notation "π" => (characterOrderMap ι ψ).toRingHom
local notation "q" n:arg => Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^n)
local notation "et" => (finiteEtale_fibre L A r).1
local notation "θ" n:arg => (universal k (ZMod (2^n))).compAddMonoidHom (Algebra.trace k L).toAddMonoidHom
local notation "χ" n:arg => orderTraceCharacterLevel ι ψ L n
local notation "mapₙ" n:arg => traceOrderLevelMorphism ι ψ L r n
local instance (n : ℕ) : Algebra (Integral k) (Level k n) := (modPow k n).toAlgebra

theorem traceOrderLevel_geometricIso (n : ℕ) {Ω : Type} [Field Ω] [IsSepClosed Ω] (f : A →+* Ω) :
    IsIso ((sitePointOf f).sheafFiber.map (extendSheafMap (π) (mapₙ n))) := by
  let Φ := sitePointOf f
  let : Algebra L Ω := (f.comp (algebraMap L A)).toAlgebra
  let base (a : L) : f (algebraMap L A a) = algebraMap L Ω a := rfl
  obtain ⟨z,hz⟩ := exists_root L Ω (f r)
  let y := (rootAtPoint r (et) f).symm ⟨z,hz⟩
  let t := rootAtPoint r (et) f y
  let F := characterSheaf r (et) (θ n)
  let G := characterSheaf r (et) (χ n)
  let V := siteObject L r (et)
  let res₀ := ModuleCat.restrictScalars.{0} (modPow k n)
  let res₁ := ModuleCat.restrictScalars.{0} (q n)
  let F' := (restrictCoeff (Spec (.of A)) (modPow k n)).obj F
  let G' := (restrictCoeff (Spec (.of A)) (q n)).obj G
  let a : (Φ.sheafFiber (A := ModuleCat (Integral k))).obj F' ≃ₗ[Integral k] Level k n := ((Φ.sheafFiberCompIso res₀).app F ≪≫ res₀.mapIso (characterStalkEvaluation r (et) (θ n) f base t).toModuleIso).toLinearEquiv
  let b : (Φ.sheafFiber (A := ModuleCat (O))).obj G' ≃ₗ[O] characterOrderLevel ι ψ n := ((Φ.sheafFiberCompIso res₁).app G ≪≫ res₁.mapIso (characterStalkEvaluation r (et) (χ n) f base t).toModuleIso).toLinearEquiv
  let w := semilinearStalkMap (π) (mapₙ n) Φ
  let x := Φ.toPresheafFiber V y F'.obj (coverGenerator r (et) (θ n))
  let x' := Φ.toPresheafFiber V y G'.obj (coverGenerator r (et) (χ n))
  have ax : a x = 1 := restrictedCharacterGenerator_value (modPow k n) r (et) (θ n) f base y
  have bx : b x' = 1 := restrictedCharacterGenerator_value (q n) r (et) (χ n) f base y
  have wx : w x = x' := (semilinearStalkMap_germ (π) (mapₙ n) Φ y _).trans
    (congrArg (Φ.toPresheafFiber V y G'.obj) (traceOrderLevelMorphism_generator ι ψ L r n))
  have one : b (w (a.symm 1)) = 1 := by rw [← a.eq_symm_apply.mpr ax,wx,bx]
  have : IsIso (extendModuleMap (π) w) := orderCyclic_baseChange ι ψ n a b w one
  rw [← extendSheafMap_stalk (π) (mapₙ n) Φ]
  change IsIso ((extendScalarsStalk (π) F' Φ).hom ≫ extendModuleMap (π) w)
  infer_instance

instance traceOrderLevel_isIso (n : ℕ) : IsIso (extendSheafMap (π) (mapₙ n)) := by
  apply (geometricStalks_conservative.isIso_iff _).mpr
  intro x
  let Ω := SeparableClosure ((Spec (.of A)).residueField x)
  let u := geometricPoint x
  let f : A →+* Ω := (Spec.preimage u).hom
  change IsIso ((Scheme.pointSmallEtale u).sheafFiber.map _)
  rw [← show Spec.map (CommRingCat.ofHom f) = u from Spec.map_preimage u]
  exact traceOrderLevel_geometricIso ι ψ L r n f

end DimensionGrowth.BettiPhaseGraph
