/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneOrderPermutationTower

/-! The universal additive character tower is a direct summand of the
Artin–Schreier permutation tower already over the integral group ring.
Both maps commute with every coefficient reduction. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EtaleLinearHom EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r : A)
local notation "X" => Spec (.of A)
local notation "et" => (finiteEtale_fibre k A r).1
local notation "res" n:arg => restrictCoeff (X) (modPow k n)
local notation "χ" n:arg => universal k (ZMod (2^n))
local notation "red" n:arg => reduce k (Nat.le_succ n)
local notation "lev" n:arg => Level k n

def universalPermutationTower : ℕᵒᵖ ⥤ ModSheaf (X) (Integral k) :=
  fourierIntegralCoefficientDiagram (fun n ↦ permutationSheaf r (et) (lev n))
    (fun n ↦ changeDeckPermutationSheaf (red n) r (et))

variable (odd : ringChar k ≠ 2)
local notation "unit" n:arg => level_card_isUnit (k := k) n odd
local notation "splitAt" n:arg => normalizedCharacterRetract r (et) (χ n) (unit n)
local notation "P" => universalPermutationTower (k := k) r
local notation "C₀" => fourierIntegralLevelDiagram (k := k) r

def universalCharacterTowerRetract : Retract (C₀) (P) := by
  let inc : (C₀) ⟶ (P) := NatTrans.ofOpSequence (fun n ↦ (res n).map (splitAt n).i) (by
    intro n
    simp only [universalPermutationTower,fourierIntegralCoefficientDiagram,fourierIntegralLevelDiagram_map_succ,Functor.ofOpSequence_map_homOfLE_succ]
    have h := characterReduction_inclusion (red n) r (et) (χ (n+1)) (χ n) (change_universal k _) (unit (n+1)) (unit n)
    apply Sheaf.hom_ext
    ext W x
    exact (ConcreteCategory.congr_hom (congrArg (fun m : characterSheaf r (et) (χ (n+1)) ⟶ _ ↦ m.hom.app W) h) x).symm)
  let proj : (P) ⟶ (C₀) := NatTrans.ofOpSequence (fun n ↦ (res n).map (splitAt n).r) (by
    intro n
    simp only [universalPermutationTower,fourierIntegralCoefficientDiagram,fourierIntegralLevelDiagram_map_succ,Functor.ofOpSequence_map_homOfLE_succ]
    have h := characterReduction_projection (red n) r (et) (χ (n+1)) (χ n) (change_universal k _) (unit (n+1)) (unit n)
    apply Sheaf.hom_ext
    ext W x
    exact (ConcreteCategory.congr_hom (congrArg (fun m : permutationSheaf r (et) (lev (n+1)) ⟶ _ ↦ m.hom.app W) h) x).symm)
  refine ⟨inc,proj,?_⟩
  apply NatTrans.ext
  funext n
  change (res n.unop).map (splitAt n.unop).i ≫ (res n.unop).map (splitAt n.unop).r = 𝟙 _
  exact ((res n.unop).map_comp _ _).symm.trans
    (((res n.unop).congr_map (splitAt n.unop).retract).trans ((res n.unop).map_id _))

theorem universalCharacterTowerRetract_projector (n : ℕ) :
    let s := universalCharacterTowerRetract (k := k) r odd
    (s.r ≫ s.i).app ⟨n⟩ = (res n).map
      ((presheafToSheaf (X).smallEtaleTopology (ModuleCat.{0} (lev n))).map
        ((↑((unit n).unit⁻¹) : lev n) • normEnd r (et) (χ n))) := by
  let sh := presheafToSheaf (X).smallEtaleTopology (ModuleCat.{0} (lev n))
  let N := normEnd r (et) (χ n)
  let c : lev n := ↑((unit n).unit⁻¹)
  change (res n).map (sh.map (c • factorThruImage N)) ≫ (res n).map (sh.map (image.ι N)) = (res n).map (sh.map (c • N))
  rw [← Functor.map_comp,← Functor.map_comp,Linear.smul_comp,image.fac]

end DimensionGrowth.Deligne
