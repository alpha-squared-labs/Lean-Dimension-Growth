/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveReduction
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricWildRestriction
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricHerbrand
import all DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticTwistedWildStalk
public import Mathlib.FieldTheory.Galois.Profinite

/-! Finite Galois restrictions for the Swan conductor on the punctured
line. At each upper index a finite collection of levels determines the
image in any fixed quotient. Herbrand compatibility at finite levels
therefore suffices to compute the absolute conductor in that quotient. -/

@[expose] public noncomputable section
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity TauCeti.IsLocalRing
open scoped WithZero TensorProduct
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
local notation "Fields" => FiniteGaloisIntermediateField F Ω
local notation "res" D => (AlgEquiv.restrictNormalHom (D : Fields) : Gal(Ω/F) →* Gal(D/F))

/-- The upper ramification group at the chosen prolongation to a finite
Galois level, viewed inside its full Galois group. -/
def finiteUpperAt (O : ValuationSubring Ω) (D : Fields) (t : ℝ) : Subgroup (Gal(D/F)) :=
  let P := O.comap (algebraMap D Ω)
  (upperRamificationGroup (P.decompositionSubgroup F) P t).map (P.decompositionSubgroup F).subtype

private theorem finiteLevelImage_finite (H : ∀ D : Fields, Subgroup (Gal(D/F))) (D : Fields) :
    ∃ J : Finset (Fields), (⨅ E, (H E).comap (res E)).map (res D) =
      (⨅ E ∈ J, (H E).comap (res E)).map (res D) := by
  classical
  let G := Gal(Ω/F)
  let S (E : Fields) : Subgroup G := (H E).comap (res E)
  let image := (⨅ E, S E).map (res D)
  let outside : Set G := (res D) ⁻¹' (image : Set (Gal(D/F)))ᶜ
  have hc : IsClosed outside := (isClosed_discrete _).preimage
    (InfiniteGalois.restrictNormalHom_continuous D.toIntermediateField)
  have closed (E : Fields) : IsClosed (S E : Set G) := (isClosed_discrete _).preimage
    (InfiniteGalois.restrictNormalHom_continuous E.toIntermediateField)
  have disj : Disjoint outside (⋂ E, (S E : Set G)) := by
    apply Set.disjoint_left.mpr
    intro g hg h
    exact hg ⟨g, Subgroup.mem_iInf.mpr (Set.mem_iInter.mp h), rfl⟩
  obtain ⟨J, excludes⟩ := hc.isCompact.elim_finite_subfamily_closed _ closed disj
  refine ⟨J, le_antisymm (Subgroup.map_mono ?_) ?_⟩
  · exact le_iInf fun E ↦ le_iInf fun _ ↦ iInf_le S E
  · rintro _ ⟨g, hg, rfl⟩
    by_contra h
    apply Set.disjoint_left.mp excludes (show g ∈ outside from h)
    exact Set.mem_iInter₂.mpr fun E hE ↦ Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hg E) hE

/-- For a fixed index and finite quotient, finitely many simultaneous
restriction conditions already determine the image of absolute upper inertia. -/
theorem upperAt_image_finite (O : ValuationSubring Ω) (D : Fields) (t : ℝ) :
    ∃ J : Finset (Fields), (upperAt F O t).map (res D) =
      (⨅ E ∈ J, (finiteUpperAt O E t).comap (res E)).map (res D) := by
  exact finiteLevelImage_finite (fun E ↦ finiteUpperAt O E t) D

/-- Restriction of automorphisms along an inclusion of finite Galois levels. -/
def finiteRestriction {D N : Fields} (le : D ≤ N) : Gal(N/F) →* Gal(D/F) :=
  letI : Algebra D N := RingHom.toAlgebra (Subsemiring.inclusion le)
  haveI : IsScalarTower F D N := IsScalarTower.of_algebraMap_eq' rfl
  AlgEquiv.restrictNormalHom D

omit [IsGalois F Ω] in
/-- The restriction used in the Swan integral takes the entire decomposition
group onto the decomposition group of the same absolute place at the smaller level. -/
theorem finiteRestriction_map_decomposition (v : ValuationSubring Ω) {D N : Fields}
    (le : D ≤ N) :
    ((v.comap (algebraMap N Ω)).decompositionSubgroup F).map (finiteRestriction le) =
      (v.comap (algebraMap D Ω)).decompositionSubgroup F := by
  let : Algebra D N := RingHom.toAlgebra (Subsemiring.inclusion le)
  have : IsScalarTower F D N := IsScalarTower.of_algebraMap_eq' rfl
  have : Normal D N := Normal.tower_top_of_normal F D N
  have : FiniteDimensional D N := FiniteDimensional.right F D N
  let w := v.comap (algebraMap N Ω)
  change (w.decompositionSubgroup F).map (AlgEquiv.restrictNormalHom D) =
    (w.comap (algebraMap D N)).decompositionSubgroup F
  ext s
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ((decompositionRestriction F D N w) ⟨g, hg⟩).property
  · intro hs
    obtain ⟨g, h⟩ := decompositionRestriction_surjective F D N w ⟨s, hs⟩
    exact ⟨g.val, g.property, congrArg Subtype.val h⟩

private theorem finiteLevelImage_of_compatible (H : ∀ D : Fields, Subgroup (Gal(D/F)))
    (compat : ∀ ⦃D N : Fields⦄ (le : D ≤ N), (H N).map (finiteRestriction le) = H D)
    (D : Fields) : (⨅ E, (H E).comap (res E)).map (res D) = H D := by
  classical
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr (iInf_le _ D)) ?_
  obtain ⟨J, enough⟩ := finiteLevelImage_finite H D
  rw [enough]
  let N := J.sup id ⊔ D
  have hd : D ≤ N := le_sup_right
  intro a ha
  rw [← compat hd] at ha
  obtain ⟨b, hb, hba⟩ := ha
  obtain ⟨g, hg⟩ := (AlgEquiv.restrictNormalHom_surjective Ω) b
  have tower {E : Fields} (le : E ≤ N) : finiteRestriction le b = (res E) g := by
    rw [← hg]
    let : Algebra E N := RingHom.toAlgebra (Subsemiring.inclusion le)
    have : IsScalarTower F E N := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower E N Ω := IsScalarTower.of_algebraMap_eq' rfl
    exact (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E N g).symm
  refine ⟨g, Subgroup.mem_iInf.mpr fun E ↦ Subgroup.mem_iInf.mpr fun mem ↦ ?_, (tower hd).symm.trans hba⟩
  have he : E ≤ N := (Finset.le_sup (f := id) mem).trans le_sup_left
  change (res E) g ∈ H E
  rw [← tower he, ← compat he]
  exact ⟨b, hb, rfl⟩

/-- Surjectivity of restriction between the finite upper groups implies
surjectivity from the absolute upper group, even at a nonhenselian base place. -/
theorem upperAt_image_of_finiteHerbrand (O : ValuationSubring Ω) (t : ℝ)
    (compat : ∀ ⦃D N : Fields⦄ (le : D ≤ N),
      (finiteUpperAt O N t).map (finiteRestriction le) = finiteUpperAt O D t) (D : Fields) :
    (upperAt F O t).map (res D) = finiteUpperAt O D t :=
  finiteLevelImage_of_compatible _ compat D

/-- The first lower ramification group inside the full finite Galois group. -/
def finiteWildAt (O : ValuationSubring Ω) (D : Fields) : Subgroup (Gal(D/F)) :=
  let V := O.comap (algebraMap D Ω)
  (ramificationGroup (V.decompositionSubgroup F) V 1).map (V.decompositionSubgroup F).subtype

omit [IsGalois F Ω] in
private theorem finitePlaceDvr (O : ValuationSubring Ω) (v : Valuation F ℤᵐ⁰)
    (nv : Function.Surjective v) (above : O.comap (algebraMap F Ω) = v.valuationSubring)
    (E : Fields) : IsDiscreteValuationRing (O.comap (algebraMap E Ω)) := by
  obtain ⟨w, nw, eq⟩ := normalizeAt v nv _ (levelAbove O E v above)
  rw [← eq]
  have : Nontrivial w.valueGroup := w.nontrivial_valueGroup_of_surjective nw
  exact w.valuationSubring_isDiscreteValuationRing

omit [IsGalois F Ω] in
/-- At a discrete place with algebraically closed residue field, finite
restriction preserves the full first lower group along every inclusion. -/
theorem finiteRestriction_map_wild (O : ValuationSubring Ω) (v : Valuation F ℤᵐ⁰)
    (nv : Function.Surjective v) (above : O.comap (algebraMap F Ω) = v.valuationSubring)
    [IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring)] (p : ℕ) [Fact p.Prime] [CharP F p]
    {D N : Fields} (le : D ≤ N) :
    (finiteWildAt O N).map (finiteRestriction le) = finiteWildAt O D := by
  let : Algebra D N := RingHom.toAlgebra (Subsemiring.inclusion le)
  have : IsScalarTower F D N := IsScalarTower.of_algebraMap_eq' rfl
  have : Normal D N := Normal.tower_top_of_normal F D N
  have : FiniteDimensional D N := FiniteDimensional.right F D N
  let V := O.comap (algebraMap N Ω)
  have : IsDiscreteValuationRing V := finitePlaceDvr O v nv above N
  have : IsDiscreteValuationRing (V.comap (algebraMap D N)) := finitePlaceDvr O v nv above D
  have : IsAlgClosed (IsLocalRing.ResidueField (V.comap (algebraMap F N))) :=
    levelAbove O N v above ▸ inferInstance
  have eq := geometricWild_map_restriction (F := F) (D := D) V p
  have h := congrArg (Subgroup.map ((V.comap (algebraMap D N)).decompositionSubgroup F).subtype) eq
  rw [Subgroup.map_map] at h
  unfold finiteWildAt
  rw [Subgroup.map_map]
  exact h

/-- The inverse limit defining wild inertia surjects onto wild inertia
at every finite Galois level of the same geometric discrete place. -/
theorem wildInertia_image (O : ValuationSubring Ω) (v : Valuation F ℤᵐ⁰)
    (nv : Function.Surjective v) (above : O.comap (algebraMap F Ω) = v.valuationSubring)
    [IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring)] (p : ℕ) [Fact p.Prime] [CharP F p]
    (D : Fields) : (⨅ E, (finiteWildAt O E).comap (res E)).map (res D) = finiteWildAt O D :=
  finiteLevelImage_of_compatible (finiteWildAt O) (fun {_ _} le ↦ finiteRestriction_map_wild O v nv above p le) D

omit [IsGalois F Ω] in
/-- All upper indices commute with finite restriction at any prolongation
of a normalized discrete place with algebraically closed residue field. -/
theorem finiteRestriction_map_upper (O : ValuationSubring Ω) (v : Valuation F ℤᵐ⁰)
    (nv : Function.Surjective v) (above : O.comap (algebraMap F Ω) = v.valuationSubring)
    [IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring)] (t : ℝ) {D N : Fields} (le : D ≤ N) :
    (finiteUpperAt O N t).map (finiteRestriction le) = finiteUpperAt O D t := by
  let : Algebra D N := RingHom.toAlgebra (Subsemiring.inclusion le)
  have : IsScalarTower F D N := IsScalarTower.of_algebraMap_eq' rfl
  have : IsGalois D N := IsGalois.tower_top_of_isGalois F D N
  have : FiniteDimensional D N := FiniteDimensional.right F D N
  let V := O.comap (algebraMap N Ω)
  have : IsDiscreteValuationRing V := finitePlaceDvr O v nv above N
  have : IsDiscreteValuationRing (V.comap (algebraMap D N)) := finitePlaceDvr O v nv above D
  have : IsAlgClosed (IsLocalRing.ResidueField (V.comap (algebraMap F N))) :=
    levelAbove O N v above ▸ inferInstance
  obtain ⟨w, nw, hw⟩ := normalizeAt v nv V (levelAbove O N v above)
  have eq := geometricUpper_map_restriction F D N V w nw hw t
  have h := congrArg (Subgroup.map ((V.comap (algebraMap D N)).decompositionSubgroup F).subtype) eq
  rw [Subgroup.map_map] at h
  unfold finiteUpperAt
  rw [Subgroup.map_map]
  exact h

/-- The absolute upper ramification group projects onto the upper group at
every finite Galois level, with the same index. -/
theorem upperAt_image (O : ValuationSubring Ω) (v : Valuation F ℤᵐ⁰)
    (nv : Function.Surjective v) (above : O.comap (algebraMap F Ω) = v.valuationSubring)
    [IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring)] (D : Fields) (t : ℝ) :
    (upperAt F O t).map (res D) = finiteUpperAt O D t :=
  upperAt_image_of_finiteHerbrand O t (fun {_ _} le ↦ finiteRestriction_map_upper O v nv above t le) D

/-- The conductor of a residual representation can be computed on its
finite quotient once the positive upper groups in finite towers satisfy
Herbrand's quotient formula at the given prolongation. -/
theorem coefficientSwan_eq_of_finiteHerbrand (O : ValuationSubring Ω) (D : Fields) (w : Valuation D ℤᵐ⁰)
    (place : O.comap (algebraMap D Ω) = w.valuationSubring)
    (compat : ∀ t : ℝ, 0 < t → ∀ ⦃A B : Fields⦄ (le : A ≤ B),
      (finiteUpperAt O B t).map (finiteRestriction le) = finiteUpperAt O A t)
    {S V W : Type} [Field S] [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S W]
    (ρ : Representation S (Gal(Ω/F)) V) (τ : Representation S (Gal(D/F)) W)
    (e : ρ.Equiv (τ.comp (res D))) : coefficientSwan O ρ = quotientUpperSwan F w τ := by
  have atD (u : ℝ) : finiteUpperAt O D u = upperGroup F w u :=
    congrArg (fun P : ValuationSubring D ↦
      (upperRamificationGroup (P.decompositionSubgroup F) P u).map (P.decompositionSubgroup F).subtype) place
  apply MeasureTheory.lintegral_congr
  intro t
  by_cases pos : 0 < t
  · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr pos), inertiaFixedCodim_quotient τ _ e,
      upperAt_image_of_finiteHerbrand O t (compat t pos), atD]
  · simp only [Set.indicator_of_notMem (fun h ↦ pos (Set.mem_Ioi.mp h))]

/-- All punctures of a residual system use the same finite Galois quotient.
Each conductor is computed on the restriction of its own prolongation. -/
theorem finiteLevelConductors {I S M : Type} [Field S] [AddCommGroup M] [Module S M] [Finite M]
    (ρ : Representation S (Gal(Ω/F)) M) (lisse : ∀ x, IsOpen {g | ρ g x = x})
    (O : I → ValuationSubring Ω) (v : I → Valuation F ℤᵐ⁰) (nv : ∀ i, Function.Surjective (v i))
    (above : ∀ i, (O i).comap (algebraMap F Ω) = (v i).valuationSubring)
    (closed : ∀ i, IsAlgClosed (IsLocalRing.ResidueField (v i).valuationSubring)) :
    ∃ (D : Fields) (τ : Representation S (Gal(D/F)) M) (w : I → Valuation D ℤᵐ⁰),
      τ.comp (res D) = ρ ∧ ∀ i, Function.Surjective (w i) ∧
        (O i).comap (algebraMap D Ω) = (w i).valuationSubring ∧
        coefficientSwan (O i) ρ = quotientUpperSwan F (w i) τ := by
  obtain ⟨D, τ, factor⟩ := finiteMonodromy_of_openStabilizers ρ lisse
  choose w nw place using fun i ↦ normalizeAt (v i) (nv i) _ (levelAbove (O i) D (v i) (above i))
  refine ⟨D,τ,w,factor,fun i ↦ ⟨nw i,(place i).symm,?_⟩⟩
  have := closed i
  apply coefficientSwan_eq_of_finiteHerbrand (O i) D (w i) (place i).symm
    (fun t _ {_ _} le ↦ finiteRestriction_map_upper (O i) (v i) (nv i) (above i) t le)
  rw [factor]
  exact Representation.Equiv.refl _

section Curve
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.additive CurveReduction.moduleSpace
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {L : E.curveSystem k P} (Q : CurveReduction E L)
local notation "K" => RatFunc (Alg k)
local notation "Ω₀" => GenericPoint (Alg k)
local notation "κ" => IsLocalRing.ResidueField Q.R

/-- A single quotient carries the residual representation at all punctures.
Finite-tower compatibility at a puncture identifies its original Swan integral
with the integral computed on this same quotient. -/
theorem CurveReduction.finiteQuotientSwan (lisse : ∀ v, IsOpen {g | extendLattice (κ) Q.ρ g v = v}) :
    ∃ (D : FiniteGaloisIntermediateField (K) (Ω₀)) (τ : Representation (κ) (Gal(D/(K))) ((κ) ⊗[Q.R] Q.V)),
      τ.comp (AlgEquiv.restrictNormalHom D) = extendLattice (κ) Q.ρ ∧
      ∀ (x : P) (w : Valuation D ℤᵐ⁰), (Q.O x).comap (algebraMap D (Ω₀)) = w.valuationSubring →
        (∀ t : ℝ, 0 < t → ∀ ⦃A B : FiniteGaloisIntermediateField (K) (Ω₀)⦄ (le : A ≤ B),
          (finiteUpperAt (Q.O x) B t).map (finiteRestriction le) = finiteUpperAt (Q.O x) A t) →
          Q.residueSwan x = quotientUpperSwan (K) w τ := by
  obtain ⟨D, τ, factor⟩ := Q.finiteResidualMonodromy lisse
  refine ⟨D, τ, factor, fun x w place compat ↦ ?_⟩
  apply coefficientSwan_eq_of_finiteHerbrand (Q.O x) D w place compat _ τ
  rw [factor]
  exact Representation.Equiv.refl _

end Curve
end DimensionGrowth.Fourier
