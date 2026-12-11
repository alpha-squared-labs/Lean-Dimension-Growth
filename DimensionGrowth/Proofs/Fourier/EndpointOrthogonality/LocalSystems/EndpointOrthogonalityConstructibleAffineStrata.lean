/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleCutRestriction
public import TauCeti.CategoryTheory.Sites.ComposeAndSheafify

/-! The finite tests of the original constructible cut control the
entire coefficient diagram even on affine strata which are not open. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom

/-- Étale inverse image commutes with restriction of module coefficients
along any ring map, including the finite quotients of the integral ring. -/
def pullbackRestrictCoefficients {X Y : Scheme.{0}} (w : X ⟶ Y) {R L : Type} [CommRing R] [CommRing L]
    (h : R →+* L) : restrictCoeff Y h ⋙ arithmeticPullback w (ModuleCat.{0} R) ≅
      arithmeticPullback w (ModuleCat.{0} L) ⋙ restrictCoeff X h := by
  let V := ModuleCat.restrictScalars.{0} h
  exact Functor.isoWhiskerRight (Sheaf.composeAndSheafifyIsoSheafCompose Y.smallEtaleTopology V).symm _ ≪≫
    (etaleBaseChange w).composeAndSheafifyCompSheafPullbackIso (ModuleCat.restrictCoextendScalarsAdj h) ≪≫
    Functor.isoWhiskerLeft _ (Sheaf.composeAndSheafifyIsoSheafCompose X.smallEtaleTopology V)

end DimensionGrowth.EndpointOrthogonality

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
variable (w : Spec (.of B) ⟶ Spec (.of (fourierComponentRing S))) [IsNoetherian (Spec (.of B))]
local notation "U" => Spec (.of B)
local notation "pb" R:arg => arithmeticPullback w (ModuleCat.{0} R)
local notation "T" => fourierIntegralLevelDiagram (k := k) M.phase
local notation "F" => ((T) ⋙ M.cut) ⋙ (pb (Λ))

/-- On any retained affine finite-test stratum, the cut diagram pulls back
to the regular diagram of its polynomial. The other finite-test outcome
gives the zero diagram. All reductions are included in both statements. -/
theorem cut_affineTestTower (φ : (A) →+* B) (hw : w = Spec.map (CommRingCat.ofHom φ))
    (baseMap : ∀ x, φ (algebraMap k (A) x) = algebraMap k B x)
    (decides : ∀ P ∈ M.cut_finite.choose, (∀ y, w y ∈ P) ∨ (∀ y, w y ∉ P)) (x : (U)) :
    (w x ∈ M.locus → Nonempty ((F) ≅ fourierIntegralLevelDiagram (k := k) (φ M.phase))) ∧
      (w x ∉ M.locus → IsZero (F)) := by
  let N := ModuleCat.of (Λ) (Λ)
  let K := (constantSheaf (X).smallEtaleTopology (ModuleCat.{0} (Λ))).obj N
  let s := geometricPoint x
  let z := s ≫ w
  let V := geometricStalks (U) (Λ) x
  let C := (arithmeticPullbackStalk w (ModuleCat.{0} (Λ)) s).app (M.cut.obj K)
  let B₀ := (arithmeticPullbackStalk w (ModuleCat.{0} (Λ)) s).app K
  let line := (Scheme.pointSmallEtale z).sheafFiberConstantSheafIso N
  have nz (zero : IsZero N) : False := by
    have : Subsingleton (Integral k) := ModuleCat.isZero_iff_subsingleton.mp zero
    exact zero_ne_one (Subsingleton.elim (0 : Integral k) 1)
  have point : z default = w x := congrArg w (geometricPoint_image x)
  rcases M.cut_finite.choose_spec w decides with yes | no
  · refine ⟨fun _ ↦ ?_,fun outside ↦ False.elim (nz ?_)⟩
    swap
    · have van := (M.cut_stalks K _ z).2 (by rwa [point])
      exact van.of_iso (C.symm ≪≫ V.mapIso (yes K).some ≪≫ B₀ ≪≫ line).symm
    apply Nonempty.intro
    apply regularResidualSheafTowerIso (k := k) (φ M.phase) (F)
    · intro a
      have := M.cut_regularReduction_epi a
      have : (pb (Λ)).IsLeftAdjoint := ((etaleBaseChange w).sheafAdjunctionContinuous
        (ModuleCat.{0} (Λ)) (X).smallEtaleTopology (U).smallEtaleTopology).isLeftAdjoint
      exact inferInstanceAs (Epi ((pb (Λ)).map (((T) ⋙ M.cut).map (homOfLE a.le_succ).op)))
    · intro a
      let q := modPow k a
      let G := levelSheaf M.phase (finiteEtale_fibre k (A) M.phase).1 a
      refine ⟨(yes ((T).obj (op a))).some ≪≫ (pullbackRestrictCoefficients w q).app G ≪≫
        (restrictCoeff (U) q).mapIso ?_⟩
      subst w
      exact characterPullback (universal k (ZMod (2^a))) φ baseMap M.phase (φ M.phase) rfl
  · refine ⟨fun inside ↦ False.elim (nz ?_),fun _ ↦ (F).isZero_iff.mpr (fun a ↦ no ((T).obj a))⟩
    let e := ((M.cut_stalks K _ z).1 (by rwa [point])).some
    exact (V.map_isZero (no K)).of_iso (C ≪≫ e ≪≫ line).symm

end DimensionGrowth.ConstructiblePhaseModel
