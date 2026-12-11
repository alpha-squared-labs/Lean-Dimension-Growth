/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzStableLattice
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticValuationWild
import Mathlib.FieldTheory.Galois.Profinite

/-! Katz, *Estimates for "singular" exponential sums*, Lemma 7.
The subgroup cut out by the first lower ramification groups at all finite
Galois levels is compact and pro-p in residue characteristic p. This
allows the rank test to be applied directly to a Galois representation. -/

@[expose] public noncomputable section
open scoped Classical WithZero MatrixGroups
namespace DimensionGrowth.Katz

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]

/-- The open normal quotients of a subgroup in the Krull topology are
p-groups as soon as its restrictions to finite extensions are p-groups. -/
theorem proP_of_finite_restrictions {p : ℕ} (W : Subgroup (Gal(Ω/F)))
    (finite : ∀ L : FiniteGaloisIntermediateField F Ω, IsPGroup p (W.map (AlgEquiv.restrictNormalHom L)))
    (U : OpenNormalSubgroup W) : IsPGroup p (W ⧸ U.toSubgroup) := by
  obtain ⟨O,ho,pre⟩ := isOpen_induced_iff.mp U.isOpen
  have mem (g : W) : g.val ∈ O ↔ g ∈ U := Set.ext_iff.mp pre g
  obtain ⟨L,inside⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois O).mp
    (ho.mem_nhds ((mem 1).mpr U.one_mem))
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup x
  let res := AlgEquiv.restrictNormalHom (F:=F) (K₁:=Ω) L
  obtain ⟨n,h⟩ := finite L ⟨res g.val,g.val,g.property,rfl⟩
  refine ⟨n,?_⟩
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply (mem _).mp
  apply inside
  rw [← L.toIntermediateField.restrictNormalHom_ker]
  change res (g.val ^ p ^ n) = 1
  rw [map_pow]
  exact congrArg Subtype.val h

variable (w : ∀ L : FiniteGaloisIntermediateField F Ω, Valuation L ℤᵐ⁰)

/-- Intersection of the inverse images of the finite lower groups.
Indices zero and one give inertia and wild inertia at a prolongation. -/
def valuationRamification (i : ℕ) : Subgroup (Gal(Ω/F)) :=
  ⨅ L : FiniteGaloisIntermediateField F Ω, (ArtinSchreierInfinity.lowerGroup F (w L) i).comap
    (AlgEquiv.restrictNormalHom L)

omit [IsGalois F Ω] in
theorem valuationRamification_isClosed (i : ℕ) :
    IsClosed (valuationRamification w i : Set (Gal(Ω/F))) := by
  rw [valuationRamification,Subgroup.coe_iInf]
  exact isClosed_iInter fun L ↦ (isClosed_discrete _).preimage
    (InfiniteGalois.restrictNormalHom_continuous L.toIntermediateField)

omit [IsGalois F Ω] in
theorem valuationWild_le_inertia : valuationRamification w 1 ≤ valuationRamification w 0 := by
  apply iInf_mono
  intro L
  apply Subgroup.comap_mono
  apply Subgroup.map_mono
  intro g hg
  exact Ideal.mem_inertia.mpr fun x ↦ Ideal.pow_le_pow_right (by decide : 0+1 ≤ 1+1)
    (Ideal.mem_inertia.mp hg x)

variable {p : ℕ} [Fact p.Prime] (normalized : ∀ L, Function.Surjective (w L))
  [∀ L, CharP (IsLocalRing.ResidueField (w L).valuationSubring) p]

include normalized in
theorem valuationWild_proP (U : OpenNormalSubgroup (valuationRamification w 1)) :
    IsPGroup p (valuationRamification w 1 ⧸ U.toSubgroup) := by
  apply proP_of_finite_restrictions
  intro L
  exact (EllipticArtinSchreier.lowerOne_isPGroup_of_residueChar (F:=F) (w L) (normalized L)).to_le
    (Subgroup.map_le_iff_le_comap.mpr (iInf_le _ L))

variable {ℓ d : ℕ} [Fact ℓ.Prime]
  (different : ℓ ≠ p) (rank : ℓ ^ d < p ∨ d < orderOf (ℓ : ZMod p))
include different rank normalized

/-- The residual-coefficient form of Katz's local assertion for a
representation of inertia, restricted to the first lower subgroup. -/
theorem valuationWild_fixes_residual
    (ρ : valuationRamification w 0 →* GL (Fin d) (ZMod ℓ)) (cont : Continuous ρ)
    (g : valuationRamification w 1) : ρ (Subgroup.inclusion (valuationWild_le_inertia w) g) = 1 := by
  let ι := Subgroup.inclusion (valuationWild_le_inertia w)
  exact residual_action_trivial different rank (valuationWild_proP w normalized)
    (ρ.comp ι) (cont.comp (continuous_subtypeVal.subtype_mk _)) g

/-- The rational-coefficient form of Katz's local assertion for a
representation of inertia, restricted to the first lower subgroup. -/
theorem valuationWild_fixes
    (ρ : Representation ℚ_[ℓ] (valuationRamification w 0) (Fin d → ℚ_[ℓ]))
    (cont : ∀ v, Continuous fun g ↦ ρ g v) (g : valuationRamification w 1) :
    ρ (Subgroup.inclusion (valuationWild_le_inertia w) g) = 1 := by
  let W := valuationRamification w 1
  have : CompactSpace W := isCompact_iff_compactSpace.mp (valuationRamification_isClosed w 1).isCompact
  let ι := Subgroup.inclusion (valuationWild_le_inertia w)
  exact rational_action_trivial different rank (valuationWild_proP w normalized)
    (ρ.comp ι) (fun v ↦ (cont v).comp (continuous_subtypeVal.subtype_mk _)) g

end DimensionGrowth.Katz
