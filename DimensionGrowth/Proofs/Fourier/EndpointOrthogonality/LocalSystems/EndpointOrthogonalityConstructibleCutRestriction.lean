/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleCutTower
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedFreeSpaceSheafTower

/-! Restriction of the actual constructible cut diagram to a retained
affine open, with its residual polynomial in the chart coordinates. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.ConstructiblePhaseModel
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom FourierConstructibleCurve ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ} {S : Set (Vec (Alg k) n)} {v : Vec (Alg k) n → Alg k}
    (M : ConstructiblePhaseModel (k := k) S v)
local notation "A" => fourierComponentRing S
local notation "X" => Spec (.of (A))
local notation "Λ" => Integral k
variable [Nontrivial (fourierComponentRing S)] [Algebra k (fourierComponentRing S)]
    {B : Type} [CommRing B] [Nontrivial B] [Algebra k B]
local notation "U" => Spec (.of B)
variable (w : Spec (.of B) ⟶ Spec (.of (fourierComponentRing S))) [IsOpenImmersion w]
local notation "pb" R:arg => arithmeticPullback w (ModuleCat.{0} R)
local notation "T" => fourierIntegralLevelDiagram (k := k) M.phase
variable [IsNoetherian (Spec (.of B))]
local notation "res" R:arg => etaleModuleOpenRestriction w R
local notation "F" => ((T) ⋙ M.cut) ⋙ (res (Λ))

/-- The actual reductions of the common constructible realization restrict
on a retained affine open to the entire regular diagram of the restricted
phase. This allows arbitrary reducible Noetherian affine opens. -/
@[no_expose] def cut_regularAffineTower (φ : (A) →+* B) (hw : w = Spec.map (CommRingCat.ofHom φ))
    (baseMap : ∀ x, φ (algebraMap k (A) x) = algebraMap k B x)
    (inside : Set.range w ⊆ M.locus) :
    (F) ≅ fourierIntegralLevelDiagram (k := k) (φ M.phase) := by
  apply regularResidualSheafTowerIso (k := k) (φ M.phase) (F)
  · intro a
    have := M.cut_regularReduction_epi a
    have : PreservesFiniteColimits (res (Λ)) :=
      preservesFiniteColimits_of_natIso (arithmeticPullbackOpenRestriction (ModuleCat.{0} (Λ)) w)
    exact inferInstanceAs (Epi ((res (Λ)).map (((T) ⋙ M.cut).map (homOfLE a.le_succ).op)))
  · intro a
    let L := Level k a
    let q := modPow k a
    let G := levelSheaf M.phase (finiteEtale_fibre k (A) M.phase).1 a
    let u := arithmeticPullbackOpenRestriction (ModuleCat.{0} (Λ)) w
    let c : (res (Λ)).obj ((restrictCoeff (X) q).obj G) ≅ (restrictCoeff (U) q).obj ((pb L).obj G) :=
      (restrictCoeff (U) q).mapIso ((arithmeticPullbackOpenRestriction (ModuleCat.{0} L) w).app G).symm
    exact ⟨(u.app _).symm ≪≫ (M.cut_restriction w inside ((T).obj (op a))).some ≪≫ u.app _ ≪≫ c ≪≫
      (restrictCoeff (U) q).mapIso (by
        subst w
        exact characterPullback (universal k (ZMod (2^a))) φ baseMap M.phase (φ M.phase) rfl)⟩

end DimensionGrowth.ConstructiblePhaseModel
