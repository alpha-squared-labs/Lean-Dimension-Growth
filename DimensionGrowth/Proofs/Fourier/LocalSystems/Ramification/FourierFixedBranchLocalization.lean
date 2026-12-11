/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import TauCeti.RingTheory.Invariant.Localization
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Localization of an invariant normalization ring at a branch fixed by the group. -/
public noncomputable section
namespace DimensionGrowth.Fourier
namespace NormalizationBranch
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A B O G : Type*} [CommRing A] [CommRing B] [CommRing O] [Group G] [Finite G]
  [Algebra A B] [Algebra B O] [MulSemiringAction G B] [SMulCommClass G A B]
  [MulSemiringAction G O]
local notation "C" => FixedPoints.subalgebra A B G
local notation "T" => FixedPoints.subalgebra ℤ O G

/-- For a finite group preserving a prime, all denominators at that prime
divide invariant denominators which still avoid the same prime. -/
theorem invariantDenominators (q : Ideal B) [q.IsPrime] (hq : ∀ g : G, g • q = q)
    (b : B) (hb : b ∉ q) : ∃ c : C, (c:B) ∉ q ∧ b ∣ (c:B) := by
  classical
  let := Fintype.ofFinite G
  let c : C := ⟨∏ g : G, g • b, fun g ↦ Finset.smul_prod_perm b g⟩
  refine ⟨c, ?_, ?_⟩
  · change (∏ g : G, g • b) ∉ q
    intro hm
    obtain ⟨g,_,hg⟩ := (inferInstance : q.IsPrime).prod_mem_iff.mp hm
    rw [← hq g] at hg
    exact hb (Ideal.smul_mem_pointwise_smul_iff.mp hg)
  · simpa only [one_smul] using
      (Finset.dvd_prod_of_mem (fun g : G ↦ g • b) (Finset.mem_univ (1:G)))

variable (eqv : ∀ (g:G) (b:B), g • algebraMap B O b = algebraMap B O (g • b))

/-- The canonical map between the two invariant rings for an equivariant inclusion. -/
def invariantLocalizationMap : C →+* T :=
  ((algebraMap B O).comp (C).val.toRingHom).codRestrict (T).toSubring
    (fun b g ↦ (eqv g (b:B)).trans (congrArg (algebraMap B O) (b.property g)))

/-- On any actual local valuation ring presented by the selected prime, taking
invariants under a finite subgroup of the decomposition group gives the local
ring of the global invariant normalization at its contracted prime. -/
theorem isLocalization_invariantBranch (q : Ideal B) [q.IsPrime] (hq : ∀ g : G, g • q = q)
    [IsLocalization.AtPrime O q] :
    letI := (invariantLocalizationMap (A:=A) eqv).toAlgebra
    IsLocalization.AtPrime (↥T) (q.under (↥C)) := by
  let := (invariantLocalizationMap (A:=A) eqv).toAlgebra
  let M := (q.under (↥C)).primeCompl
  have : IsLocalization (Algebra.algebraMapSubmonoid B M) O := by
    refine (IsLocalization.iff_of_le_of_exists_dvd _ q.primeCompl ?_ ?_).mpr inferInstance
    · rintro _ ⟨t,ht,rfl⟩
      exact ht
    · intro b hb
      obtain ⟨c,hc,hd⟩ := invariantDenominators (A:=A) q hq b hb
      exact ⟨(c:B),⟨c,hc,rfl⟩,hd⟩
  apply TauCeti.FixedPoints.isLocalization_of_mem_range_iff
    (fun g : G ↦ MulSemiringAction.toRingHom G B g)
    (fun g : G ↦ MulSemiringAction.toRingHom G O g) eqv Subtype.val_injective
    (fun b ↦ ⟨fun ⟨t,ht⟩ ↦ ht ▸ t.property, fun h ↦ ⟨⟨b,h⟩,rfl⟩⟩)
    Subtype.val_injective
    (fun b ↦ ⟨fun ⟨t,ht⟩ ↦ ht ▸ t.property, fun h ↦ ⟨⟨b,h⟩,rfl⟩⟩)
  intro b
  rfl

/-- Taking the fixed rings gives the simultaneous localization of the invariant
tower. Both fixed rings may use denominators from the bottom fixed ring, even
when H is a nonnormal subgroup. -/
theorem isLocalization_invariantSubgroupTower (q : Ideal B) [q.IsPrime]
    (hq : ∀ g : G, g • q = q) [IsLocalization.AtPrime O q] (H : Subgroup G) :
    letI := (Subalgebra.inclusion (show C ≤ FixedPoints.subalgebra A B H from
      fun _ hb g ↦ hb g.val)).toAlgebra
    letI := (invariantLocalizationMap (A:=A) (G:=H) (fun g b ↦ eqv g.val b)).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (FixedPoints.subalgebra A B H)
      (q.under (↥C)).primeCompl) (FixedPoints.subalgebra ℤ O H) := by
  let CH := FixedPoints.subalgebra A B H
  let h : C ≤ CH := fun _ hb g ↦ hb g.val
  let := (Subalgebra.inclusion h).toAlgebra
  let := (invariantLocalizationMap (A:=A) (G:=H) (fun g b ↦ eqv g.val b)).toAlgebra
  let M := (q.under (↥C)).primeCompl
  let N := Algebra.algebraMapSubmonoid CH M
  have : IsLocalization (Algebra.algebraMapSubmonoid B N) O := by
    refine (IsLocalization.iff_of_le_of_exists_dvd _ q.primeCompl ?_ ?_).mpr inferInstance
    · rintro _ ⟨s,⟨t,ht,rfl⟩,rfl⟩
      exact ht
    · intro b hb
      obtain ⟨c,hc,hd⟩ := invariantDenominators (A:=A) q hq b hb
      exact ⟨(c:B),⟨algebraMap (↥C) (↥CH) c,⟨c,hc,rfl⟩,rfl⟩,hd⟩
  apply TauCeti.FixedPoints.isLocalization_of_mem_range_iff
    (fun g : H ↦ MulSemiringAction.toRingHom H B g)
    (fun g : H ↦ MulSemiringAction.toRingHom H O g) (fun g b ↦ eqv g.val b) Subtype.val_injective
    (fun b ↦ ⟨fun ⟨t,ht⟩ ↦ ht ▸ t.property, fun h ↦ ⟨⟨b,h⟩,rfl⟩⟩)
    Subtype.val_injective
    (fun b ↦ ⟨fun ⟨t,ht⟩ ↦ ht ▸ t.property, fun h ↦ ⟨⟨b,h⟩,rfl⟩⟩)
  intro b
  rfl

/-- The stalk of the normalization in the fixed field is canonically isomorphic
to the subgroup-invariant valuation ring, compatibly with the normalization. -/
def invariantBranchEquiv (q : Ideal B) [q.IsPrime] (hq : ∀ g : G, g • q = q)
    [IsLocalization.AtPrime O q] :
    letI := (invariantLocalizationMap (A:=A) eqv).toAlgebra
    Localization.AtPrime (q.under (↥C)) ≃ₐ[C] (↥T) := by
  let := (invariantLocalizationMap (A:=A) eqv).toAlgebra
  have := isLocalization_invariantBranch (A:=A) eqv q hq
  exact IsLocalization.algEquiv (q.under (↥C)).primeCompl _ _

end NormalizationBranch
end DimensionGrowth.Fourier
