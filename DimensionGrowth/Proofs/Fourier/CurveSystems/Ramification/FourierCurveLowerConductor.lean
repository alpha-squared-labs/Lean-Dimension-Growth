/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveCommonCover
import all DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineConstituents
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateConstituents
import TauCeti.RingTheory.Valuation.RamificationGroup
import TauCeti.Algebra.GroupWithZero.Range

/-! Evaluate the upper-numbering Swan integral by the finite lower ramification filtration.
Both the groups and the truncation depend only on the place of the chosen finite cover. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory Module MeasureTheory TauCeti.IsLocalRing
open scoped WithZero Classical ENNReal
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity FixedSquareEllipticOpen
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section Local
variable {F N S V : Type} [Field F] [Field N] [Algebra F N] [FiniteDimensional F N]
    [Field S] [AddCommGroup V] [Module S V] (w : Valuation N ℤᵐ⁰) (τ : Representation S (Gal(N/F)) V)
local notation "O" => w.valuationSubring
local notation "G" => (O).decompositionSubgroup F
local notation "φ" => herbrandFun (G) (O)
local notation "Gₗ" i => ramificationGroup (G) (O) i

/-- The finite lower-numbering expression for the Swan conductor. Index zero only
enters as the order of inertia in the denominator. -/
def lowerConductorSum (m : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range m, (inertiaFixedCodim τ (lowerGroup F w (i+1)) : ℝ≥0∞) *
    ENNReal.ofReal ((Nat.card (Gₗ (i+1 : ℕ)) : ℝ) / Nat.card (Gₗ 0))

omit [FiniteDimensional F N] in
private theorem lowerGroup_eq_map (i : ℕ) : (Gₗ i).map (G).subtype = lowerGroup F w i := by
  rw [ramificationGroup_def, show ((i : ℤ)+1).toNat = i+1 by omega]
  rfl

/-- On the upper interval ending at φ(m), the Swan integral is exactly the sum
through the m-th lower group. No truncation hypothesis or representation finiteness is needed here. -/
theorem lowerConductorSum_eq_integral (m : ℕ) :
    (∫⁻ u : ℝ in Set.Ioc 0 ((φ) m), (inertiaFixedCodim τ (upperGroup F w u) : ℝ≥0∞)) = lowerConductorSum w τ m := by
  induction m with
  | zero => simp [lowerConductorSum,herbrandFun_zero]
  | succ m ih =>
    let a : ℝ := (φ) m
    let b : ℝ := (φ) ((m+1 : ℕ) : ℝ)
    have ha : 0 ≤ a := by simp [a]
    have hab : a ≤ b := (herbrandFun_strictMono (G) (O)).monotone (by exact_mod_cast Nat.le_succ m)
    have group (u : ℝ) (hu : u ∈ Set.Ioc a b) : upperGroup F w u = lowerGroup F w (m+1) := by
      change (upperRamificationGroup (G) (O) u).map _ = _
      rw [upperRamificationGroup_eq_of_herbrandFun_lt_of_le (G) (O) (i := (m+1 : ℕ))
        (by simpa [a] using hu.1) (by simpa [b] using hu.2),lowerGroup_eq_map]
    have width : b-a = (Nat.card (Gₗ (m+1 : ℕ)) : ℝ) / Nat.card (Gₗ 0) := by
      have h := herbrandFun_sub_herbrandFun_of_le (G) (O) (i := (m+1 : ℕ))
        (a := (m : ℝ)) (b := ((m+1 : ℕ) : ℝ)) (by push_cast; linarith) (by push_cast; linarith) (by simp)
      simpa [a,b] using h
    change (∫⁻ u : ℝ in Set.Ioc 0 b, _) = _
    rw [← Set.Ioc_union_Ioc_eq_Ioc ha hab,lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),ih]
    rw [setLIntegral_congr_fun (g := fun _ ↦ (inertiaFixedCodim τ (lowerGroup F w (m+1)) : ℝ≥0∞))
      measurableSet_Ioc (fun u hu ↦ by rw [group u hu]),setLIntegral_const,Real.volume_Ioc,width]
    simp only [lowerConductorSum, Finset.sum_range_succ]

/-- The lower group vanishes after a finite index chosen independently of all coefficient modules. -/
theorem exists_lowerConductorCutoff (normalized : Function.Surjective w) :
    ∃ m : ℕ, lowerGroup F w m = ⊥ := by
  have : Nontrivial w.valueGroup := w.nontrivial_valueGroup_of_surjective normalized
  have : IsDiscreteValuationRing (O) := w.valuationSubring_isDiscreteValuationRing
  obtain ⟨n,hn⟩ := exists_forall_ramificationGroup_eq_bot (G) (O)
  refine ⟨n.toNat,?_⟩
  rw [← lowerGroup_eq_map,hn _ (by omega),Subgroup.map_bot]

/-- Once the m-th lower group is trivial, its predecessors compute the entire upper integral. -/
theorem quotientUpperSwan_eq_lowerConductorSum (m : ℕ) (stop : lowerGroup F w m = ⊥) :
    quotientUpperSwan F w τ = lowerConductorSum w τ m := by
  have lo : (Gₗ m) = ⊥ := by
    apply Subgroup.map_injective (G).subtype_injective
    rw [lowerGroup_eq_map,stop,Subgroup.map_bot]
  have tail (u : ℝ) (hu : (φ) m < u) : upperGroup F w u = ⊥ := by
    change (upperRamificationGroup (G) (O) u).map _ = ⊥
    suffices h : upperRamificationGroup (G) (O) u = ⊥ by rw [h,Subgroup.map_bot]
    apply eq_bot_iff.mpr
    rw [← lo, ← ramificationGroupReal_intCast, ← upperRamificationGroup_herbrandFun]
    exact upperRamificationGroup_antitone (G) (O) (by simpa using hu.le)
  have fixed : Representation.invariants (τ.comp (⊥ : Subgroup (Gal(N/F))).subtype) = ⊤ := by
    apply top_unique
    intro x _ g
    change τ g.val x = x
    rw [show g.val = 1 from g.property,map_one]
    rfl
  have zero : inertiaFixedCodim τ ⊥ = 0 := by rw [inertiaFixedCodim,fixed,finrank_top,Nat.sub_self]
  rw [← lowerConductorSum_eq_integral,quotientUpperSwan,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro u
  by_cases pos : 0 < u
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr pos)]
    by_cases le : u ≤ (φ) m
    · rw [Set.indicator_of_mem (show u ∈ Set.Ioc 0 ((φ) m) from ⟨pos,le⟩)]
    · rw [Set.indicator_of_notMem (fun h : u ∈ Set.Ioc 0 ((φ) m) ↦ le h.2),tail u (lt_of_not_ge le),zero,Nat.cast_zero]
  · rw [Set.indicator_of_notMem (fun h : u ∈ Set.Ioi 0 ↦ pos h),
      Set.indicator_of_notMem (fun h : u ∈ Set.Ioc 0 ((φ) m) ↦ pos h.1)]

end Local

attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {L : E.curveSystem k P} {Q : CurveReduction E L} (D : DescendedCurveCohomology Q)
    (C : CommonConductorCover Q)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "F₀" => RatFunc (Alg k)
local notation "ρ₀" => extendLattice (κ) Q.ρ

/-- The lower cutoff at a puncture can be chosen before choosing a residual constituent. -/
@[expose] def CommonConductorCover.cutoff (x : P) : ℕ :=
  Classical.choose (exists_lowerConductorCutoff (F := F₀) (C.w x) (C.normalized x))

variable {M : Type} [AddCommGroup M] [Module (IsLocalRing.ResidueField Q.R) M]
    {σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) M}

include D in
/-- All absolute conductors of all subquotients are the finite sums on these fixed filtrations. -/
theorem CommonConductorCover.swan_eq_lowerSum (h : GenericSubquotient (ρ₀) σ) (x : P) :
    coefficientSwan (Q.O x) σ = lowerConductorSum (C.w x) (C.action h) (C.cutoff x) :=
  (C.swan D h x).trans (quotientUpperSwan_eq_lowerConductorSum _ _ _
    (Classical.choose_spec (exists_lowerConductorCutoff (F := F₀) (C.w x) (C.normalized x))))

/-- Exact finite-group form of the residual rank test on the given integral curve. -/
def CommonConductorCover.lowerRank (A : GenericCurveLocalSystem (Alg k) D.u σ)
    (h : GenericSubquotient (ρ₀) σ) : Prop :=
  let := Fintype.ofEquiv P D.boundary
  (finrank (κ) ((fourierCompactModuleFunctor D.u (κ) 1).obj A.F) : ℝ) =
    (finrank (κ) M : ℝ) * (Nat.card (punctures (Alg k) D.u) - 2) +
      ∑ x, (lowerConductorSum (C.w (D.boundary.symm x)) (C.action h) (C.cutoff (D.boundary.symm x))).toReal

theorem CommonConductorCover.finiteConductorWitness_iff_lowerRank [FiniteDimensional (κ) M]
    (A : GenericCurveLocalSystem (Alg k) D.u σ) (h : GenericSubquotient (ρ₀) σ) :
    D.finiteConductorWitness σ A ↔ C.lowerRank D A h := by
  let := Fintype.ofEquiv P D.boundary
  constructor
  · rintro ⟨N,τ,w,factor,places,rank⟩
    have cond (x : P) : coefficientSwan (Q.O x) σ = quotientUpperSwan (F₀) (w x) τ := by
      have := coordinatePlaceResidue_closed x.val
      apply coefficientSwan_eq_of_finiteHerbrand (Q.O x) N (w x) (places x)
        (fun t _ {_ _} le ↦ finiteRestriction_map_upper _ (parameterPlace x.val)
          (parameterPlace_surjective x.val) (D.above x) t le)
      rw [factor]
      exact Representation.Equiv.refl _
    simpa only [CommonConductorCover.lowerRank,← cond, C.swan_eq_lowerSum D h] using rank
  · intro rank
    refine ⟨C.N,C.action h,C.w,C.action_comp h,C.above,?_⟩
    simpa only [CommonConductorCover.lowerRank,← C.swan_eq_lowerSum D h,C.swan D h] using rank

/-- Choose one finite Galois level for the original lattice, then test the remaining
simple factors using only finite sums of codimensions on that same level. -/
def IntegralCurveLowerConductorModels (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (L : E.curveSystem k P),
    ringChar k ≠ 2 → ∃ (Q : CurveReduction E L) (D : DescendedCurveCohomology Q) (C : CommonConductorCover Q),
      ¬IsPGroup 2 (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).asGroupHom.range →
      ∀ {M : Type} [AddCommGroup M] [Module (IsLocalRing.ResidueField Q.R) M]
        [FiniteDimensional (IsLocalRing.ResidueField Q.R) M]
        (σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) M)
        (A : GenericCurveLocalSystem (Alg k) D.u σ) (h : GenericSubquotient (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ) σ),
        σ.IsIrreducible → (∃ g, σ g ≠ 1) → ¬IsCoordinateCharacter (P := P) σ →
        ¬IsGeometricAffineCharacter (P := P) σ → C.lowerRank D A h

theorem lowerConductorModels_iff_remainingAffine :
    IntegralCurveLowerConductorModels E ↔ IntegralCurveRemainingAffineConductorModels E := by
  constructor
  · intro models k _ _ P L odd
    obtain ⟨Q,D,C,rank⟩ := models k P L odd
    refine ⟨Q,D,?_⟩
    intro wild M _ _ _ σ A h simple nt coord aff
    exact (C.finiteConductorWitness_iff_lowerRank D A h).mpr (rank wild σ A h simple nt coord aff)
  · intro models k _ _ P L odd
    obtain ⟨Q,D,test⟩ := models k P L odd
    obtain ⟨C⟩ := D.commonConductorCover
    refine ⟨Q,D,C,?_⟩
    intro wild M _ _ _ σ A h simple nt coord aff
    exact (C.finiteConductorWitness_iff_lowerRank D A h).mp (test wild σ A h simple nt coord aff)

theorem descentModels_of_lowerConductorModels (models : IntegralCurveLowerConductorModels E) :
    IntegralCurveDescentModels E :=
  descentModels_of_remainingAffineConductorModels (lowerConductorModels_iff_remainingAffine.mp models)

end DimensionGrowth.Fourier
