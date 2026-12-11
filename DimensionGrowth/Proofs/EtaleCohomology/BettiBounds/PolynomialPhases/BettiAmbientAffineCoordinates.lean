/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierChartPresentation
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierAmbientPhase
import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalPhaseFibre

/-! The unsigned multiplier chart, with its original structure map and
evaluated polynomial, is the Cartesian affine space of dimension m+n. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.Frobenius
namespace DimensionGrowth.BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (m n : ℕ)
local notation "chart" => multiplierChartAlgebra (L:=L) (1 : Poly Ω m)
local notation "Z" => ↥(multiplierRing (chart) n)
local notation "loc" => algebraMap (Poly Ω m) (Localization.Away (1 : Poly Ω m))
local notation "idx" => (Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv
local notation "u" => IsLocalization.atOne (Poly Ω m) (chart)
local notation "pr" => multiplierSpec (multiplierGround (chart) n)
local notation "g" => multiplierSpec (V:=CommAlgCat.of L Ω) (W:=chart) (multiplierChartGround (L:=L) (1 : Poly Ω m))
local notation "base" => MvPolynomial.mapAlgHom (σ:=Fin (m+n)) (Algebra.ofId L Ω)

def ambientAffineCoordinates : Poly Ω (m+n) ≃ₐ[L] Z :=
  ((renameEquiv Ω (idx).symm).restrictScalars L).trans
    (((sumAlgEquiv Ω (Fin n) (Fin m)).restrictScalars L).trans
      ((mapAlgEquiv (Fin n) ((u).restrictScalars L)).trans (multiplierCoordinates (chart) n)))

theorem ambientAffineCoordinates_phase (P : MvPolynomial (Fin n ⊕ Fin m) L) :
    ambientAffineCoordinates L Ω m n ((base) (rename (idx) P)) =
      multiplierAmbientEvaluation (chart) (loc) (map (algebraMap L Ω) P) := by
  have e : ((u).restrictScalars L).toRingHom = (loc) :=
    RingHom.ext fun t ↦ (u).commutes t
  change multiplierCoordinates (chart) n (map ((u).restrictScalars L).toRingHom
    (sumAlgEquiv Ω _ _ (rename (idx).symm (map (algebraMap L Ω) (rename (idx) P))))) = _
  rw [e,map_rename,rename_rename,Equiv.symm_comp_self,rename_id_apply]
  rfl

theorem ambientAffineCoordinates_constant (c : Ω) :
    ambientAffineCoordinates L Ω m n (C c) =
      multiplierGround (chart) n (multiplierChartGround (L:=L) (1 : Poly Ω m) c) := by
  change multiplierCoordinates (chart) n (map ((u).restrictScalars L).toRingHom
    (sumAlgEquiv Ω _ _ (rename (idx).symm (C c)))) = _
  rw [rename_C,sumAlgEquiv_C_inl,map_C,multiplierCoordinates_C]
  exact congrArg (multiplierGround (chart) n) ((u).commutes (C c))

def ambientAffineChange : Poly L (m+n) →ₐ[L] Z :=
  (ambientAffineCoordinates L Ω m n).toAlgHom.comp (base)

theorem ambientAffineChange_cartesian :
    IsPullback (Spec.map (CommRingCat.ofHom (ambientAffineChange L Ω m n).toRingHom))
      ((pr) ≫ (g)) (Spec.algebraMap L (Poly L (m+n))) (specAlgebraMap L Ω) := by
  let e := ambientAffineCoordinates L Ω m n
  let a := Spec.map (CommRingCat.ofHom e.toRingHom)
  have : IsIso (CommRingCat.ofHom e.toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have : IsIso a := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)))
  let b := Spec.map (CommRingCat.ofHom (base).toRingHom)
  have s : IsPullback b (Spec.algebraMap Ω (Poly Ω (m+n))) (Spec.algebraMap L (Poly L (m+n))) (specAlgebraMap L Ω) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map (algebraMap L Ω) (Fin (m+n)))).flip
  have hp : a ≫ b = Spec.map (CommRingCat.ofHom (ambientAffineChange L Ω m n).toRingHom) :=
    (Spec.map_comp _ _).symm
  have hg : a ≫ Spec.algebraMap Ω (Poly Ω (m+n)) = (pr) ≫ (g) := by
    unfold a Spec.algebraMap multiplierSpec
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (ambientAffineCoordinates_constant L Ω m n)))
  apply s.of_iso (asIso a).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp only [Iso.refl_hom,Category.comp_id,Iso.symm_hom,asIso_inv]
    exact (IsIso.inv_hom_id_assoc a b).symm.trans (congrArg (inv a ≫ ·) hp)
  · simp only [Iso.refl_hom,Category.comp_id,Iso.symm_hom,asIso_inv]
    exact (IsIso.inv_hom_id_assoc a _).symm.trans (congrArg (inv a ≫ ·) hg)
  · simp
  · simp
end DimensionGrowth.BettiPhaseGraph
