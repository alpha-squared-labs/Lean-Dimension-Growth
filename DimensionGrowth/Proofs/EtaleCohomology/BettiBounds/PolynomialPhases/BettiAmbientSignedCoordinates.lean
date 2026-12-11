/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedCoordinateBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierChartPresentation
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierAmbientPhase
import Mathlib.RingTheory.MvPolynomial.Localization

/-! The marked multiplier chart is the scalar extension of the coordinate
principal open. The chosen order of coordinates places the original variables
before the multipliers, including the coordinate carrying the sign. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.Frobenius
namespace DimensionGrowth.BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] {m : ℕ} (n : ℕ) (j : Fin m)
local notation "idx" => (Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv
local notation "v" => (idx) (Sum.inr j)
local notation "chart" => multiplierChartAlgebra (L:=L) (X j : Poly Ω m)
local notation "marked" R:arg => signedCoordinateRing R (v)
local notation "loc" => algebraMap (Poly Ω m) (Localization.Away (X j : Poly Ω m))
local notation "inc" R:arg => algebraMap (Poly R (m+n)) (marked R)
local notation "ground" => multiplierGround (chart) n
local notation "Z" => ↥(multiplierRing (chart) n)
local notation "split" => (renameEquiv Ω (idx).symm).trans (sumAlgEquiv Ω (Fin n) (Fin m))

private theorem split_markedVar :
    (split) (X (v)) = C (X j) := by
  change sumAlgEquiv Ω _ _ (rename (idx).symm (X (v))) = _
  rw [rename_X, Equiv.symm_apply_apply, sumAlgEquiv_X_inr]

section Localization
attribute [local instance] MvPolynomial.algebraMvPolynomial
local notation "pots" => (Submonoid.powers (X j : Poly Ω m)).map (C (σ:=Fin n))

private theorem markSubmonoid :
    (Submonoid.powers (X (v) : Poly Ω (m+n))).map (split).toRingEquiv.toMonoidHom = (pots) := by
  rw [Submonoid.map_powers, Submonoid.map_powers]
  exact congrArg Submonoid.powers (split_markedVar Ω n j)

@[no_expose] def markedRingCoordinates : (marked Ω) ≃+* (Z) :=
  (IsLocalization.ringEquivOfRingEquiv (marked Ω) (Poly (chart) n) (split).toRingEquiv
    (markSubmonoid Ω n j)).trans (multiplierCoordinates (chart) n).toRingEquiv

private theorem markedRingCoordinates_polynomial (f : Poly Ω (m+n)) :
    markedRingCoordinates L Ω n j ((inc Ω) f) = multiplierCoordinates (chart) n (map (loc) ((split) f)) := by
  apply congrArg (multiplierCoordinates (chart) n)
  exact IsLocalization.ringEquivOfRingEquiv_eq (S:=marked Ω) (Q:=Poly (chart) n) (markSubmonoid Ω n j) f
end Localization

private theorem markedRingCoordinates_constant (c : Ω) :
    markedRingCoordinates L Ω n j (algebraMap Ω (marked Ω) c) =
      (ground) (multiplierChartGround (L:=L) (X j : Poly Ω m) c) := by
  rw [IsScalarTower.algebraMap_apply Ω (Poly Ω (m+n)) (marked Ω), markedRingCoordinates_polynomial]
  change multiplierCoordinates (chart) n (map (loc) (sumAlgEquiv Ω _ _ (rename (idx).symm (C c)))) = _
  rw [rename_C,sumAlgEquiv_C_inl,map_C,multiplierCoordinates_C]
  exact congrArg (ground) ((IsScalarTower.algebraMap_apply Ω (Poly Ω m) (chart) c).symm)

@[no_expose] def ambientSignedCoordinates : (marked Ω) ≃ₐ[L] (Z) :=
  .ofCommutes (markedRingCoordinates L Ω n j) (fun a ↦ by
    rw [IsScalarTower.algebraMap_apply L Ω (marked Ω), markedRingCoordinates_constant,
      (multiplierChartGround (L:=L) (X j : Poly Ω m)).commutes a,(ground).commutes])

def ambientSignedChange : (marked L) →ₐ[L] (Z) :=
  (ambientSignedCoordinates L Ω n j).toAlgHom.comp (signedCoordinateChange L Ω (v))

theorem ambientSignedChange_phase (P : MvPolynomial (Fin n ⊕ Fin m) L) :
    ambientSignedChange L Ω n j ((inc L) (rename (idx) P)) =
      multiplierAmbientEvaluation (chart) (loc) (map (algebraMap L Ω) P) := by
  change markedRingCoordinates L Ω n j (signedCoordinateChange L Ω (v) _) = _
  rw [signedCoordinateChange_polynomial, markedRingCoordinates_polynomial]
  change multiplierCoordinates (chart) n (map (loc)
    (sumAlgEquiv Ω _ _ (rename (idx).symm (map (algebraMap L Ω) (rename (idx) P))))) = _
  rw [map_rename,rename_rename,Equiv.symm_comp_self,rename_id_apply]
  rfl

theorem ambientSignedChange_mark :
    ambientSignedChange L Ω n j ((inc L) (X (v))) = (ground) ((loc) (X j)) := by
  change markedRingCoordinates L Ω n j (signedCoordinateChange L Ω (v) _) = _
  rw [signedCoordinateChange_polynomial, markedRingCoordinates_polynomial]
  change multiplierCoordinates (chart) n (map (loc) ((split) (map (algebraMap L Ω) (X (v))))) = _
  rw [map_X,split_markedVar,map_C,multiplierCoordinates_C]

local notation "pr" => multiplierSpec (ground)
local notation "g" => multiplierSpec (V:=CommAlgCat.of L Ω) (W:=chart) (multiplierChartGround (L:=L) (X j : Poly Ω m))

theorem ambientSignedChange_cartesian :
    IsPullback (Spec.map (CommRingCat.ofHom (ambientSignedChange L Ω n j).toRingHom))
      ((pr) ≫ (g)) (Spec.algebraMap L (marked L)) (specAlgebraMap L Ω) := by
  let e := ambientSignedCoordinates L Ω n j
  let a := Spec.map (CommRingCat.ofHom e.toRingHom)
  have : IsIso (CommRingCat.ofHom e.toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have : IsIso a := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)))
  let b := Spec.map (CommRingCat.ofHom (signedCoordinateChange L Ω (v)).toRingHom)
  let sq := signedCoordinateChange_cartesian L Ω (v)
  have hp : a ≫ b = Spec.map (CommRingCat.ofHom (ambientSignedChange L Ω n j).toRingHom) := (Spec.map_comp _ _).symm
  have hg : a ≫ Spec.algebraMap Ω (marked Ω) = (pr) ≫ (g) := by
    unfold a Spec.algebraMap multiplierSpec
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (markedRingCoordinates_constant L Ω n j)))
  apply sq.of_iso (asIso a).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp only [Iso.refl_hom,Category.comp_id,Iso.symm_hom,asIso_inv]
    exact (IsIso.inv_hom_id_assoc a b).symm.trans (congrArg (inv a ≫ ·) hp)
  · simp only [Iso.refl_hom,Category.comp_id,Iso.symm_hom,asIso_inv]
    exact (IsIso.inv_hom_id_assoc a _).symm.trans (congrArg (inv a ≫ ·) hg)
  · simp
  · simp

end DimensionGrowth.BettiPhaseGraph
