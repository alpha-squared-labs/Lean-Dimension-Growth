/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightPureEndStalks
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveEndomorphismTate
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticEndomorphismData
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldExtensionPointTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldValuedPointSum

/-! The `Claim.detectTopWeight` endomorphism data of a smooth geometrically connected arithmetic
curve. The original parameters are identified with the scheme's field-valued
points, and the weight-i part of their original spectra with the Frobenius
powers of a single positive-rank representation. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius Matrix
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

section FieldPoints
variable {K : Type} [Field K] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f]
  (L : Type) [Field L] [Finite L] [Algebra K L]

/-- The closed point hit by a point over a finite field extension. -/
@[expose]
def topWeightClosedPointOfFieldPoint (v : fieldValuedPoints f L) : closedPoints Y :=
  let c := fieldValuedPointsEquiv f L v
  ⟨c.1,(isClosed_and_dvd_of_residueEmbeddings f L c.1 c.2).1⟩

/-- Forgetting closedness gives the image of the original field-valued point. -/
theorem topWeightClosedPointOfFieldPoint_val (v : fieldValuedPoints f L) :
    (topWeightClosedPointOfFieldPoint f L v).val = (fieldValuedPointsEquiv f L v).1 := rfl

private theorem closedPoint_realized_over_ownDegree (y : closedPoints Y)
    (h : Module.finrank K L = residueDegree f y.val) :
    ∃ v : fieldValuedPoints f L, topWeightClosedPointOfFieldPoint f L v = y := by
  have count : 0 < Nat.card (residueEmbeddings f L y.val) := by
    rw [natCard_residueEmbeddings,h,ite_eq_left (dvd_refl _)]
    exact residueDegree_pos f y.val y.property
  obtain ⟨σ⟩ := (Nat.card_pos_iff.mp count).1
  refine ⟨(fieldValuedPointsEquiv f L).symm ⟨y.val,σ⟩,Subtype.ext ?_⟩
  change (fieldValuedPointsEquiv f L ((fieldValuedPointsEquiv f L).symm _)).1 = _
  rw [Equiv.apply_symm_apply]

/-- Count the field-valued points above each closed point with its residue-degree multiplicity. -/
theorem fieldPoint_finsum_closedPoints [Finite K] [QuasiCompact f]
    {M : Type*} [AddCommMonoid M] (w : closedPoints Y → M) :
    ∑ᶠ v : fieldValuedPoints f L, w (topWeightClosedPointOfFieldPoint f L v) =
      ∑ᶠ (y : closedPoints Y) (_ : residueDegree f y.val ∣ Module.finrank K L), residueDegree f y.val • w y := by
  classical
  let W (z : Y) := if h : z ∈ closedPoints Y then w ⟨z,h⟩ else 0
  let C := (closedPointsDegreeLE f (Module.finrank K L)).filter
    (fun y ↦ residueDegree f y.val ∣ Module.finrank K L)
  calc
    _ = ∑ᶠ v : fieldValuedPoints f L, W (fieldValuedPointsEquiv f L v).1 := by
      apply finsum_congr
      intro v
      have hv : (fieldValuedPointsEquiv f L v).1 ∈ closedPoints Y :=
        (topWeightClosedPointOfFieldPoint f L v).property
      simp only [W,dite_eq_left hv]
      rfl
    _ = ∑ y ∈ C, residueDegree f y.val • w y := by
      rw [finsum_fieldValuedPoints_eq_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp only [W,dite_eq_left y.property]
    _ = _ := by
      symm
      apply finsum_cond_eq_sum_of_cond_iff
      intro y _
      simp only [C,Finset.mem_filter,closedPointsDegreeLE,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
      exact ⟨fun hd ↦ ⟨Nat.le_of_dvd Module.finrank_pos hd,hd⟩,And.right⟩

end FieldPoints

variable {k : Type} [Field k] [Fintype k] {p n : ℕ}
  (H : EtaleData) (A : Phase k p n) (ψ : AddChar k ℂ) (i : ℕ) (S : Set (Vec (Alg k) p))
  (F : ℕ → TopWeightExtension k) {K : Type} [Field K] [Fintype K]
  [∀ m, Algebra K (F m).carrier] [∀ m, Module.Finite K (F m).carrier]
  (degree : ∀ m, 0 < m → Module.finrank K (F m).carrier = m)
  (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj] [ConnectedSpace X.obj]
  (f : X.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  [SmoothOfRelativeDimension 1 f]
  [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap K (Alg K)))))]
  (J : CompactificationOf (Over.mk f)) (b q : ℕ) [Fact b.Prime] [CharP K b] (hcard : Fintype.card K = b^q)
  (hℓ : 2 ≠ b) (ι : ℚ_[2] →+* ℂ) (x : GeometricPoint X.obj) {r : ℕ} (rank : 0 < r)
  (ρ : EtaleFundamentalGroup X.obj x →* GL (Fin r) ℚ_[2]) (cont : Continuous ρ)
local notation "E" m:arg => (F (m)).carrier
local notation "Z" y:arg => ((ρ (geometricFrobeniusFamily f x y)).val.charpoly.map ι).roots
local notation "τ" => kroneckerRepresentation (contragredient ρ) ρ
local notation "hc" => continuous_kroneckerRepresentation _ _ (continuous_contragredient cont) cont
local notation "T" => LAdicSheaf.representationSheaf B X x (τ) (hc)
local notation "φ" y:arg => LAdicSheaf.rationalStalkFrobenius B X 2 (T) (y).val
  (finite_residueField f (y).val (y).property)

omit [SmoothOfRelativeDimension 1 f]
  [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap K (Alg K)))))] in
include degree J hcard hℓ cont in
/-- Matching the original filtered spectra with the powers of one lisse
representation over every extension gives its End moment in dimension
`a` when its compact End representation contains the top Tate eigenvalue. -/
theorem topWeightEndomorphismData_of_pureStratum (a : ℕ) (dim : topologicalKrullDim X.obj ≤ a)
    (tate : Module.End.HasEigenvalue (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
      B X 2 f J (Alg K) b q hcard (T) ((2*a:ℕ):ℤ)).hom ((Fintype.card K:ℚ_[2])^a))
    (parameters : ∀ m, 0 < m → ↥((F m).points S) ≃ fieldValuedPoints f (E m))
    (spectrum : ∀ m (hm : 0 < m) (v : (F m).points S),
      let y := topWeightClosedPointOfFieldPoint f (E m) (parameters m hm v)
      (H.eigenvalues A ψ (F m).embedding v.val i).filter
        (fun z ↦ ‖z‖ = (residueSize (E m))^((i:ℝ)/2)) =
        (Z y).map (· ^ (m / residueDegree f y.val))) :
    Nonempty (TopWeightEndomorphismData H A ψ i a S) := by
  classical
  have : Nonempty X.obj := ConnectedSpace.toNonempty
  let R (y : closedPoints X.obj) := (residueSize (E (residueDegree f y.val)))^((i:ℝ)/2)
  have positive (y) : 0 < R y := Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have pure (y : closedPoints X.obj) (z : ℂ) (hz : ((ρ (geometricFrobeniusFamily f x y)).val.charpoly.map ι).IsRoot z) :
      ‖z‖ = R y := by
    let d := residueDegree f y.val
    have hd : 0 < d := residueDegree_pos f y.val y.property
    obtain ⟨v,hv⟩ := closedPoint_realized_over_ownDegree f (E d) y (degree d hd)
    have eq := spectrum d hd ((parameters d hd).symm v)
    dsimp only at eq
    rw [Equiv.apply_symm_apply,hv] at eq
    change _ = (Z y).map (· ^ (d / d)) at eq
    simp only [Nat.div_self hd,pow_one,Multiset.map_id'] at eq
    have mem := (Polynomial.mem_roots (((ρ (geometricFrobeniusFamily f x y)).val.charpoly_monic.map ι).ne_zero)).mpr hz
    rw [← eq] at mem
    exact (Multiset.mem_filter.mp mem).2
  obtain ⟨mixed,realizable⟩ := pureEndSheaf_weights B X x 2 f ρ cont ι (b^q) R positive pure
  apply topWeightEndomorphismData_of_arithmeticStratum H A ψ i a S F degree B X f J b q hcard hℓ ι (T)
    dim (LAdicSheaf.representationSheaf_isLisse B X x (τ) (hc)) mixed realizable tate
  intro m hm
  let : IsNoetherian (fieldExtensionScheme B X f (E m)).obj := isNoetherian_fieldExtensionScheme B X f (E m)
  let e := parameters m hm
  let : Fintype (fieldValuedPoints f (E m)) := Fintype.ofEquiv _ e
  let w (y : closedPoints X.obj) := LinearMap.trace ℚ_[2] _ ((φ y) ^ (m / residueDegree f y.val))
  have atPoint (v : (F m).points S) : (F m).endTrace H A ψ i v.val =
      ι (w (topWeightClosedPointOfFieldPoint f (E m) (e v))) :=
    (pureEndSheaf_stalkTrace_topWeightPowers B X x 2 f ρ cont ι _ _ _ _ _ (spectrum m hm v)).symm
  calc
    _ = ι (∑ᶠ v : fieldValuedPoints f (E m), w (topWeightClosedPointOfFieldPoint f (E m) v)) := by
      rw [finsum_eq_sum_of_fintype,map_sum,← Finset.sum_coe_sort ((F m).points S)]
      exact (Fintype.sum_congr _ _ atPoint).trans
        (e.sum_comp (fun v ↦ ι (w (topWeightClosedPointOfFieldPoint f (E m) v))))
    _ = _ := by
      rw [fieldPoint_finsum_closedPoints,degree m hm,
        @LAdicSheaf.finsum_rationalStalkFrobenius_fieldExtension B X 2 inferInstance
          (fun _ _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance)
          K _ f inferInstance inferInstance (E m) _ _ _ inferInstance inferInstance (T)
          inferInstance inferInstance m (degree m hm) hm.ne']
      simp only [nsmul_eq_mul,w]

include degree J hcard hℓ rank cont in
/-- On a smooth geometrically connected curve the top Tate class follows
from positive rank of the same representation. -/
theorem topWeightEndomorphismData_of_pureCurveStratum
    (parameters : ∀ m, 0 < m → ↥((F m).points S) ≃ fieldValuedPoints f (E m))
    (spectrum : ∀ m (hm : 0 < m) (v : (F m).points S),
      let y := topWeightClosedPointOfFieldPoint f (E m) (parameters m hm v)
      (H.eigenvalues A ψ (F m).embedding v.val i).filter
        (fun z ↦ ‖z‖ = (residueSize (E m))^((i:ℝ)/2)) =
        (Z y).map (· ^ (m / residueDegree f y.val))) :
    Nonempty (TopWeightEndomorphismData H A ψ i 1 S) := by
  have : Nonempty X.obj := ConnectedSpace.toNonempty
  exact topWeightEndomorphismData_of_pureStratum H A ψ i S F degree B X f J b q hcard hℓ ι x ρ cont 1
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 f).le
    (by simpa using curveEndomorphism_tateRoot B X 2 f J (Alg K) b q hcard hℓ x rank ρ cont) parameters spectrum

end DimensionGrowth
