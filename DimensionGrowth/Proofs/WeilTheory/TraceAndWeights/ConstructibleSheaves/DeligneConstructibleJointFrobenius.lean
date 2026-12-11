/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleStacksSign
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleUniversalRetract

/-! The canonical Frobenius on the original signed coefficient is the
restriction to the image of the joint character projector on the two
permutation sheaves, after the dyadic limit and chosen specialization. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients EtaleLinearHom BettiPhaseGraph
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
section Linear
variable {K : Type} [Field K] {U V : ModuleCat.{1} K} (s : Retract U V) (a : U ⟶ U) (b : V ⟶ V) (inc : a ≫ s.i = s.i ≫ b)
local notation "W" => (s.r ≫ s.i).hom.range

include inc in
theorem retractFrobenius_stable : ∀ x ∈ (W), b.hom x ∈ (W) := by
  rintro _ ⟨x,rfl⟩
  refine ⟨s.i (a (s.r x)),?_⟩
  have h := ConcreteCategory.congr_hom s.retract (a (s.r x))
  change s.r (s.i (a (s.r x))) = a (s.r x) at h
  change s.i (s.r (s.i (a (s.r x)))) = b (s.i (s.r x))
  rw [h]
  exact ConcreteCategory.congr_hom inc (s.r x)

theorem retractFrobenius_charpoly [Module.Finite K U] [Module.Finite K V] :
    a.hom.charpoly = (b.hom.restrict (retractFrobenius_stable s a b inc)).charpoly := by
  have inj : Function.Injective s.i.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  have ran : s.i.hom.range = (W) := by
    change _ = LinearMap.range (s.i.hom.comp s.r.hom)
    rw [LinearMap.range_comp_of_range_eq_top s.i.hom (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective s.r).mp inferInstance))]
  let e := (LinearEquiv.ofInjective s.i.hom inj).trans (LinearEquiv.ofEq _ _ ran)
  have eq : e.conj a.hom = b.hom.restrict (retractFrobenius_stable s a b inc) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    apply Subtype.ext
    change s.i (a (e.symm (e x))) = b (s.i x)
    rw [e.symm_apply_apply]
    exact ConcreteCategory.congr_hom inc x
  rw [← eq,LinearEquiv.charpoly_conj]
end Linear

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (r u : A) (et : Algebra.Etale A (KummerSign.Cover u)) (odd : ringChar k ≠ 2)
local notation "Λ" => Integral k
local notation "X" => Spec (.of A)
local notation "Sg" => KummerSign.signSheaf u et (Λ)
local notation "Q" => KummerSign.permutationSheaf u et (Λ)
local notation "C" => fourierIntegralLevelDiagram (k := k) r
local notation "P" => universalPermutationTower (k := k) r
variable (H : (ℕᵒᵖ ⥤ ModSheaf (Spec (.of A)) (Integral k)) ⥤ ModuleCat.{1} Coeff) [H.Additive]
local notation "A₀" => (signedTower (k := k) r u et)
local notation "A₁" => ((P) ⋙ tensorCoefficientRight (Sg))
local notation "A₂" => ((P) ⋙ tensorCoefficientRight (Q))

/-- The additive character retract is integral. The quadratic transfer
is normalized by two after the field specialization. -/
def jointPermutationRetract : Retract (H.obj (A₀)) (H.obj (A₂)) := by
  let t := ((universalCharacterTowerRetract (k := k) r odd).map ((Functor.whiskeringRight _ _ _).obj (tensorCoefficientRight (Sg)))).map H
  let T := KummerSign.tensorDiagram (P) ⋙ H
  have : T.Additive := inferInstanceAs (KummerSign.tensorDiagram (P) ⋙ H).Additive
  let s : Retract (H.obj (A₁)) (H.obj (A₂)) := {
    i := T.map (KummerSign.inclusion u et (Λ))
    r := (2:Coeff)⁻¹ • T.map (KummerSign.transfer u et (Λ))
    retract := by
      change T.map _ ≫ ((2:Coeff)⁻¹ • T.map _) = 𝟙 _
      rw [Linear.comp_smul,← T.map_comp,KummerSign.inclusion_transfer,T.map_add,T.map_id,← two_smul Coeff,smul_smul]
      simp }
  exact t.trans s

variable (Fr : H ⟶ H)
local notation "s" => jointPermutationRetract r u et odd H

theorem jointPermutationRetract_frobenius :
    Fr.app (A₀) ≫ (s).i = (s).i ≫ Fr.app (A₂) := by
  let a := (universalCharacterTowerRetract (k := k) r odd).i
  let t := Functor.whiskerRight a (tensorCoefficientRight (Sg))
  let q := (KummerSign.tensorDiagram (P)).map (KummerSign.inclusion u et (Λ))
  change _ ≫ H.map t ≫ H.map q = (H.map t ≫ H.map q) ≫ _
  calc
    _ = (H.map t ≫ Fr.app (A₁)) ≫ H.map q := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ H.map q) (Fr.naturality t).symm)
    _ = H.map t ≫ H.map q ≫ Fr.app (A₂) := (Category.assoc _ _ _).trans (congrArg (H.map t ≫ ·) (Fr.naturality q).symm)
    _ = _ := (Category.assoc _ _ _).symm

theorem jointPermutationFrobenius_charpoly [Module.Finite Coeff (H.obj (A₀))] [Module.Finite Coeff (H.obj (A₂))] :
    (Fr.app (A₀)).hom.charpoly = ((Fr.app (A₂)).hom.restrict
      (retractFrobenius_stable (s) _ _ (jointPermutationRetract_frobenius r u et odd H Fr))).charpoly :=
  retractFrobenius_charpoly (s) _ _ (jointPermutationRetract_frobenius r u et odd H Fr)

end DimensionGrowth.Deligne
