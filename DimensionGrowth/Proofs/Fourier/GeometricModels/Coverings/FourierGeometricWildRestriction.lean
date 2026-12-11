/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricInertia
public import TauCeti.RingTheory.LocalRing.RamificationGroup.Graded

/-! Restriction of the first lower ramification group at a geometric
discrete place in equal characteristic. -/

public noncomputable section
open IsLocalRing TauCeti.IsLocalRing
namespace DimensionGrowth.Fourier

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (O : ValuationSubring L) [IsDiscreteValuationRing O]
local notation "basePlace" => O.comap (algebraMap F L)
local notation "decomp" => O.decompositionSubgroup F

/-- At a geometric discrete place, the first lower group is a Sylow
subgroup of the whole decomposition group. -/
theorem geometricWild_isSylow (p : ℕ) [Fact p.Prime] [CharP L p]
    [IsAlgClosed (ResidueField (basePlace))] :
    ∃ P : Sylow p (decomp), P.toSubgroup = ramificationGroup (decomp) O 1 := by
  let f := placeInclusion (F := F) O
  let := f.toAlgebra
  have : IsLocalHom (algebraMap (basePlace) O) := inferInstanceAs (IsLocalHom f)
  have onto : Function.Surjective (algebraMap (ResidueField (basePlace)) (ResidueField O)) :=
    (IsAlgClosed.ringHom_bijective_of_isIntegral _ (placeResidueMap_isIntegral (F := F) O)).surjective
  have : Algebra.IsSeparable (ResidueField (basePlace)) (ResidueField O) :=
    ⟨onto.forall.mpr fun a ↦ isSeparable_algebraMap a⟩
  have : SMulCommClass (decomp) (basePlace) O := ⟨fun g a x ↦ Subtype.ext (by
    change g.val (algebraMap F L a.val * x.val) = algebraMap F L a.val * g.val x.val
    rw [map_mul, g.val.commutes])⟩
  have : FaithfulSMul (decomp) O := ⟨fun {g h} same ↦ Subtype.ext (AlgEquiv.ext fun x ↦
    DFunLike.congr_fun (IsFractionRing.ringHom_ext (A := O) (f1 := g.val.toRingHom)
      (f2 := h.val.toRingHom) (fun a ↦ congrArg Subtype.val (same a))) x)⟩
  have charO : (p : O) = 0 := Subtype.ext (CharP.cast_eq_zero L p)
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by simpa only [map_natCast, map_zero] using congrArg (residue O) charO)
  have index := not_dvd_index_ramificationGroup_one (G := decomp) (S := O) (basePlace) p
  change ¬p ∣ (ramificationGroup (decomp) O 1).relIndex (ramificationGroup (decomp) O 0) at index
  rw [ramificationGroup_zero_eq_inertiaSubgroup, inertia_eq_top_of_closed_residue,
    Subgroup.relIndex_top_right] at index
  exact ⟨(isPGroup_ramificationGroup (decomp) O p (i := 1) one_pos).toSylow index, rfl⟩

/-- In a finite normal tower over a discrete geometric place of characteristic
`p`, restriction takes the upper field's first lower group onto the lower
field's first lower group. -/
theorem geometricWild_map_restriction {D : Type*} [Field D] [Algebra F D] [Algebra D L]
    [IsScalarTower F D L] [Normal F D] [Normal F L] [Normal D L] [FiniteDimensional F D]
    [FiniteDimensional D L] (p : ℕ) [Fact p.Prime] [CharP F p]
    [IsAlgClosed (ResidueField (basePlace))] [IsDiscreteValuationRing (O.comap (algebraMap D L))] :
    (ramificationGroup (decomp) O 1).map (decompositionRestriction F D L O) =
      ramificationGroup ((O.comap (algebraMap D L)).decompositionSubgroup F)
        (O.comap (algebraMap D L)) 1 := by
  let V := O.comap (algebraMap D L)
  have same : V.comap (algebraMap F D) = O.comap (algebraMap F L) := by
    ext x
    change algebraMap D L (algebraMap F D x) ∈ O ↔ algebraMap F L x ∈ O
    rw [← IsScalarTower.algebraMap_apply F D L]
  have : IsAlgClosed (ResidueField (V.comap (algebraMap F D))) := same ▸ inferInstance
  have : CharP D p := charP_of_injective_algebraMap (algebraMap F D).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  obtain ⟨P, hP⟩ := geometricWild_isSylow (F := F) O p
  obtain ⟨Q, hQ⟩ := geometricWild_isSylow (F := F) V p
  have normal : Q.toSubgroup.Normal := hQ ▸ inferInstance
  let := Sylow.unique_of_normal Q normal
  have eq := Subsingleton.elim (P.mapSurjective (decompositionRestriction_surjective F D L O)) Q
  simpa only [Sylow.coe_mapSurjective, hP, hQ] using congrArg Sylow.toSubgroup eq

end DimensionGrowth.Fourier
