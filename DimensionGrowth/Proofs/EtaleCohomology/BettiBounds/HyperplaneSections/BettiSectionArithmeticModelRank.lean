/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionArithmeticModelCoordinates
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionArithmeticModelChange

/-! Closed finite-field coordinates give a section defined over one extension,
with exactly the complementary ranks of the original arithmetic model. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.BettiPhaseGraph
open BettiIncidenceBaseChange EllipticArtinSchreier WeilDeformation
attribute [local instance] HasDerivedCategory.standard sectionRestrictionPush sectionRestrictionSheaf
  restrictionPolyIntegrallyClosed sectionRestrictionPolyNoeth restrictionMarkedIntegrallyClosed sectionRestrictionMarkedNoeth
  sectionRestrictionMarkedFiniteType sectionRestrictionPolyFiniteType
set_option quotPrecheck false
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 50000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  (L M Ω : Type) [Field L] [Fintype L] [Algebra k L] [Field M] [Fintype M] [Algebra k M] [Algebra L M]
  [Field Ω] [Algebra k Ω] [Algebra L Ω] [Algebra M Ω] [IsScalarTower k L Ω] [IsScalarTower k M Ω]
  [IsScalarTower L M Ω] [IsAlgClosure L Ω] [IsAlgClosure M Ω] [IsAlgClosed Ω]
  {d : ℕ} (j : Fin (d+1)) (a : Fin d ≃ {z : Fin (d+1) // z ≠ j})
  (e : Fin (d+1) ≃ Option (Fin d)) (u : Fin (d+1) → M)
local notation "geo" => algebraMap M Ω ∘ u
local notation "extP" P:arg => MvPolynomial.map (algebraMap L M) P
local notation "cut" => sectionAffineMap j a e u
local notation "iA" => Spec.map (CommRingCat.ofHom (sectionAffineMap j a e (geo)).toRingHom)
local notation "pA" t:arg => Spec.algebraMap Ω (Poly Ω t)
local notation "B" => parameterSite
local notation "A" T:arg z:arg => signedCoordinateRing T z
local notation "spec" g:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom g))

omit [Fintype L] [Fintype M] [IsAlgClosure L Ω] [IsAlgClosure M Ω] [IsAlgClosed Ω] in
theorem model_extends {t : ℕ} (P : Poly L t) :
    map (algebraMap L Ω) P = map (algebraMap M Ω) (extP P) := by
  rw [map_map,← IsScalarTower.algebraMap_eq L M Ω]

variable (P : Poly L (d+1))
local notation "polyChange" m:arg => Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ:=Fin m) (algebraMap M Ω)))

/-- An arbitrary compactification of the concrete geometric section can be
used for the finite-level input. Its coefficients still come from L. -/
theorem additiveModel_complementRanks (odd : ringChar k ≠ 2) (J : CompactificationOf (Over.mk (pA (d+1))))
    (JZ : CompactificationOf (Over.mk ((iA) ≫ (pA (d+1)))))
    (surj : SectionModelSurjections (iA) (pA (d+1)) J JZ d (additiveModelLevel ι ψ L Ω P)) (r : ℕ) (le : r ≤ d) :
    sectionPhaseRank ι ψ P (2*(d+1)-r) ≤ sectionPhaseRank ι ψ ((cut) (extP P)) (2*d-r) := by
  let f := sectionAffineMap j a e (geo)
  have struct : (iA) ≫ (pA (d+1)) = (pA d) := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext f.comp_algebraMap)
  let sq (t : ℕ) := (isPullback_SpecMap_of_isPushout _ _ _ _ (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map
    (algebraMap M Ω) (Fin t))).flip
  have sqY : IsPullback (polyChange d) ((iA) ≫ (pA (d+1))) (Spec.algebraMap M (Poly M d)) (specAlgebraMap M Ω) :=
    struct ▸ sq d
  have comm : (polyChange d) ≫ (spec (cut)) = (iA) ≫ (polyChange (d+1)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun p ↦ sectionAffineMap_changeCoefficients j a e u (algebraMap M Ω) p))
  have : QuasiCompact ((iA) ≫ (pA (d+1))) := struct ▸ inferInstance
  have eqn := model_extends L M Ω P
  rw [sectionPhaseRank_changeField ι ψ L M Ω P (extP P) eqn odd]
  exact sectionPhaseRank_of_geometricSurjections ι ψ (extP P) _ (cut) rfl odd (polyChange (d+1))
    (polyChange d) (iA) (pA (d+1)) (sq (d+1)) sqY comm J JZ _ _
    ((surj.of_iso (additiveModelLevel_change ι ψ L M Ω P (extP P) eqn odd)) r le)

variable (v : Fin (d+1)) (w : Fin d) (mark : e v = some w)
local notation "iS" => spec (markedSectionMap j a e (geo) v w mark)
local notation "pS" z:arg => Spec.algebraMap Ω (A Ω z)
local notation "kS" T:arg z:arg => Spec.algebraMap T (A T z)
local notation "MC" z:arg => spec (signedCoordinateChange M Ω z)
local notation "oddF" F:arg odd:arg => (Algebra.ringChar_eq k F) ▸ odd
local notation "point" T:arg z:arg => GeometricPoint (Spec (.of (A T z)))
local notation "Jfin" T:arg z:arg => CompactificationOf (Over.mk (kS T z))

/-- On the marked principal open the section's quadratic character is
the Kummer character of the surviving coordinate. -/
theorem markedModel_complementRanks (odd : ringChar k ≠ 2)
    (x : point L v) (y : point M v) (z : point M w) (c : Jfin L v) (cM : Jfin M v) (cZ : Jfin M w)
    (J : CompactificationOf (Over.mk (pS v))) (JZ : CompactificationOf (Over.mk ((iS) ≫ (pS v))))
    (surj : SectionModelSurjections (iS) (pS v) J JZ d (signedModelLevel ι ψ L Ω v P x (oddF L odd))) (r : ℕ) (le : r ≤ d) :
    signedCoordinateCompactRank v (B) ι ψ x c (oddF L odd) P (2*(d+1)-r:ℕ) ≤
      signedCoordinateCompactRank w (B) ι ψ z cZ (oddF M odd) ((cut) (extP P)) (2*d-r:ℕ) := by
  let f := markedSectionMap j a e (geo) v w mark
  have struct : (iS) ≫ (pS v) = (pS w) := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext f.comp_algebraMap)
  have sqZ : IsPullback (MC w) ((iS) ≫ (pS v)) (kS M w) (specAlgebraMap M Ω) :=
    struct ▸ signedCoordinateChange_cartesian M Ω w
  have comm : (MC w) ≫ (spec (markedSectionMap j a e u v w mark)) = (iS) ≫ (MC v) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (markedSectionMap_changeCoefficients j a e u v w mark Ω))
  have : QuasiCompact ((iS) ≫ (pS v)) := struct ▸ inferInstance
  have eqn := model_extends L M Ω P
  rw [signedCoordinateCompactRank_changeField ι ψ L M Ω P (extP P) eqn v x c y cM odd]
  exact signedCoordinateCompactRank_of_geometricSurjections ι ψ v w (extP P) _ (markedSectionMap j a e u v w mark)
    (markedSectionMap_polynomial j a e u v w mark _) (markedSectionMap_mark j a e u v w mark) odd _ y z cM cZ
    (MC v) (MC w) (iS) (pS v) (signedCoordinateChange_cartesian M Ω v) sqZ comm J JZ _ _
    ((surj.of_iso (signedModelLevel_change ι ψ L M Ω P (extP P) eqn v x y odd)) r le)

end DimensionGrowth.BettiPhaseGraph
