/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneCharacterReduction
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramComparison

/-! The actual regular Artin–Schreier character tower splits off the
permutation tower in odd characteristic, before and after applying a
geometric cut, compact cohomology, inverse limit and specialization. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EtaleLinearHom EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r : A)
local notation "X" => Spec (.of A)
local notation "et" => (finiteEtale_fibre k A r).1
local notation "θ" n:arg => universal k (ZMod (2^n))
local notation "red" n:arg => reduce k (Nat.le_succ n)
local notation "res" n:arg => restrictCoeff (X) (modPow k n)
local notation "Sh" => ModSheaf (X) (Integral k)

def geometricPermutationLevels : ℕᵒᵖ ⥤ Sh :=
  fourierIntegralCoefficientDiagram (fun n ↦ permutationSheaf r (et) (Level k n))
    (fun n ↦ changeDeckPermutationSheaf (red n) r (et))

variable (odd : ringChar k ≠ 2)
local notation "unit" n:arg => level_card_isUnit (k := k) n odd
local notation "splitAt" n:arg => normalizedCharacterRetract r (et) (θ n) (unit n)
local notation "C" => fourierIntegralLevelDiagram (k := k) r
local notation "P" => geometricPermutationLevels (k := k) r

/-- The two arrows split the universal character tower with its original
reduction maps over the integral group ring. -/
def geometricCharacterTowerRetract : Retract (C) (P) := by
  let incl : (C) ⟶ (P) := NatTrans.ofOpSequence (fun n ↦ (res n).map (splitAt n).i) (by
    intro n
    simp only [fourierIntegralLevelDiagram_map_succ,geometricPermutationLevels,fourierIntegralCoefficientDiagram,
      Functor.ofOpSequence_map_homOfLE_succ]
    have h := characterReduction_inclusion (red n) r (et) (θ (n+1)) (θ n)
      (change_universal k _) (unit (n+1)) (unit n)
    apply Sheaf.hom_ext
    ext W x
    exact (ConcreteCategory.congr_hom (congrArg (fun u : levelSheaf r (et) (n+1) ⟶ _ ↦ u.hom.app W) h) x).symm)
  let proj : (P) ⟶ (C) := NatTrans.ofOpSequence (fun n ↦ (res n).map (splitAt n).r) (by
    intro n
    simp only [fourierIntegralLevelDiagram_map_succ,geometricPermutationLevels,fourierIntegralCoefficientDiagram,
      Functor.ofOpSequence_map_homOfLE_succ]
    have h := characterReduction_projection (red n) r (et) (θ (n+1)) (θ n)
      (change_universal k _) (unit (n+1)) (unit n)
    apply Sheaf.hom_ext
    ext W x
    exact (ConcreteCategory.congr_hom (congrArg
      (fun u : permutationSheaf r (et) (Level k (n+1)) ⟶ _ ↦ u.hom.app W) h) x).symm)
  refine ⟨incl,proj,?_⟩
  apply NatTrans.ext
  funext n
  change (res n.unop).map (splitAt n.unop).i ≫ (res n.unop).map (splitAt n.unop).r = 𝟙 _
  exact ((res n.unop).map_comp _ _).symm.trans
    (((res n.unop).congr_map (splitAt n.unop).retract).trans ((res n.unop).map_id _))

/-- At every dyadic precision the projector of the integral tower is the
normalized character-weighted sum of deck translations on the cover. -/
theorem geometricCharacterTower_projector (n : ℕ) :
    let t := geometricCharacterTowerRetract r odd
    (t.r ≫ t.i).app ⟨n⟩ =
      (res n).map ((presheafToSheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} (Level k n))).map
        ((↑((unit n).unit⁻¹) : Level k n) • normEnd r (et) (θ n))) := by
  let sh := presheafToSheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} (Level k n))
  let N := normEnd r (et) (θ n)
  let c : Level k n := ↑((unit n).unit⁻¹)
  change (res n).map (sh.map (c • factorThruImage N)) ≫ (res n).map (sh.map (image.ι N)) =
    (res n).map (sh.map (c • N))
  rw [← (res n).map_comp,← sh.map_comp,Linear.smul_comp,image.fac]

variable {Y : Scheme.{0}}

/-- Realize a tower on one affine chart using the same compactification,
mask and coefficient specialization at every level. -/
def geometricCompactLevels (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j] (cut : (Sh) ⥤ (Sh))
    (i : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : (ℕᵒᵖ ⥤ (Sh)) ⥤ ModuleCat.{0} Coeff := by
  let F := (Functor.whiskeringRight ℕᵒᵖ (Sh) (ModuleCat.{0} (Integral k))).obj
    (cut ⋙ fourierCompactModuleFunctor j (Integral k) i)
  let L : (ℕᵒᵖ ⥤ ModuleCat.{0} (Integral k)) ⥤ ModuleCat.{0} (Integral k) := lim
  exact F ⋙ L ⋙ ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)

/-- The natural retraction survives any geometric cut, compact cohomology,
inverse limit and specialization at the original character. -/
def geometricCharacterCompactRetract (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j] (cut : (Sh) ⥤ (Sh))
    (i : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    Retract ((geometricCompactLevels j cut i ι ψ).obj (C)) ((geometricCompactLevels j cut i ι ψ).obj (P)) :=
  (geometricCharacterTowerRetract r odd).map (geometricCompactLevels j cut i ι ψ)

end DimensionGrowth.Deligne
