/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneUnitDeckOperators
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneUnitDeckCompactification
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicIntegralDirectImageCohomology

/-! The permutation system and the constant coefficients on its finite
arithmetic cover have the same compact characteristic polynomial, with
multiplicities. This supplies the stratum demanded by the deck realization. -/
@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Arithmetic compactifications in the trace-formula category with a
finite morphism extending precisely the two-root cover. -/
theorem unitDeckCover_arithmeticModels (k E : Type) [Field k] [Fintype k] [Field E] [Algebra k E] [NeZero (2:E)]
    {R : Type} [CommRing R] [Algebra E R] [Algebra.FiniteType E R] (r s : R) (unit : IsUnit s) :
    ∃ (Y : CompactificationOf (Over.mk (Spec.algebraMap E R)))
      (X : CompactificationOf (Over.mk (Spec.algebraMap E (deckPairRing k r s)))) (b : X.space ⟶ Y.space),
      IsFinite b ∧ b ≫ Y.toBase = X.toBase ∧ IsPullback (Spec.algebraMap R (deckPairRing k r s)) X.immersion Y.immersion b := by
  obtain ⟨M,W,i,g,oi,fin,sq⟩ := unitDeckCover_compactification k E r s unit
  let Y : CompactificationOf (Over.mk (Spec.algebraMap E R)) :=
    ⟨StructuredArrow.mk (Y := Over.mk M.p) (Over.homMk (U := Over.mk (Spec.algebraMap E R)) M.j M.obj.ι_π),
      inferInstanceAs (IsOpenImmersion M.j),inferInstanceAs (IsProper M.p)⟩
  have fac : i ≫ g ≫ M.p = Spec.algebraMap E (deckPairRing k r s) := by
    rw [← Category.assoc,← sq.w,Category.assoc,M.obj.ι_π]
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    rfl
  let X : CompactificationOf (Over.mk (Spec.algebraMap E (deckPairRing k r s))) :=
    ⟨StructuredArrow.mk (Y := Over.mk (g ≫ M.p)) (Over.homMk i fac),oi,inferInstanceAs (IsProper (g ≫ M.p))⟩
  exact ⟨Y,X,g,fin,rfl,sq⟩

section FiniteCover

variable {B : BigEtaleSite.{0}} {X Y : B.Scheme} [hX : IsNoetherian X.obj] [hY : IsNoetherian Y.obj]
    (π : X ⟶ Y) [IsFinite (B.inclusion.map π)] [Etale (B.inclusion.map π)]
    {E : Type} [Field E] [Fintype E] (fX : X.obj ⟶ Spec (.of E)) [LocallyOfFiniteType fX] [QuasiCompact fX] [IsSeparated fX]
    (jX : CompactificationOf (Over.mk fX))
    (fY : Y.obj ⟶ Spec (.of E)) [LocallyOfFiniteType fY] [QuasiCompact fY] [IsSeparated fY]
    (jY : CompactificationOf (Over.mk fY)) (b : jX.space ⟶ jY.space) [IsIntegralHom b]
    (base : b ≫ jY.toBase = jX.toBase) (sq : IsPullback (B.inclusion.map π) jX.immersion jY.immersion b)
    (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e) (hp : 2 ≠ p) (ι : ℚ_[2] →+* ℂ)
local notation "L" => LAdicSheaf.constantSystem B X 2
local notation "F" => coverPermutationSystem π
local notation "τ" => @LAdicSheaf.padicTowerFiniteEtaleDirectImageIso B 2 inferInstance inferInstance inferInstance inferInstance
    X Y hX hY π inferInstance inferInstance (L)
    (LAdicSheaf.isFiniteTypeLocallyConstant_level_of_isLisse _ (Marmon.constantTower_isLisse B X))
local notation "PY" i:arg => arithmeticCompactPolynomial B Y fY jY p e card hp ι (F) i
local notation "PX" i:arg => arithmeticCompactPolynomial B X fX jX p e card hp ι (L) i

include base sq

theorem coverPermutationSystem_charpoly (i : ℤ) : (PY i) = (PX i) := by
  let α := @LAdicSheaf.rationalGeometricCompactlySupportedCohomologyIntegralIso B 2 inferInstance
    inferInstance inferInstance inferInstance X Y hX hY E _ fX jX fY jY (B.inclusion.map π) b inferInstance
    base sq (Alg E) _ _ (L) (F) (τ) i
  let t := LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B Y 2 fY jY (Alg E) p e card (F) i
  let u := LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X 2 fX jX (Alg E) p e card (L) i
  have eq : t ≫ α.hom = α.hom ≫ u := @LAdicSheaf.rationalGeometricCompactlySupportedCohomologyIntegralIso_hom_frobenius B 2 inferInstance
    inferInstance inferInstance inferInstance X Y hX hY E _ _ fX jX fY jY (B.inclusion.map π) b inferInstance
    base sq (Alg E) _ _ (L) (F) (τ) p e inferInstance inferInstance card i
  let := arithmeticCompact_finite B Y fY jY p e card hp (F) i
  let := arithmeticCompact_finite B X fX jX p e card hp (L) i
  have conj : α.toLinearEquiv.conj t.hom = u.hom := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := α.toLinearEquiv.surjective x
    change α.toLinearEquiv (t.hom (α.toLinearEquiv.symm (α.toLinearEquiv v))) = u.hom (α.toLinearEquiv v)
    rw [LinearEquiv.symm_apply_apply]
    exact ConcreteCategory.congr_hom eq v
  change t.hom.charpoly.map ι = u.hom.charpoly.map ι
  rw [← conj,LinearEquiv.charpoly_conj]

theorem coverPermutationSystem_weightSource (i : ℕ) (z : ℂ) (root : (PY (i : ℤ)).IsRoot z) :
    CompactWeightSource E ι i z := by
  rw [coverPermutationSystem_charpoly π fX jX fY jY b base sq p e card hp ι] at root
  exact CompactWeightSource.stratum B X fX jX p e card hp i le_rfl root

theorem coverPermutationSystem_pointCount (d : ℕ) (dim : topologicalKrullDim X.obj ≤ d) :
    (Nat.card (EtaleSections fX) : ℂ) =
      ∑ i ∈ Finset.range (2*d+1), (-1 : ℂ)^i * ((PY (i : ℤ)).roots).sum := by
  simp_rw [coverPermutationSystem_charpoly π fX jX fY jY b base sq p e card hp ι]
  exact constantCompact_pointCount B X fX jX p e card hp ι d dim

end FiniteCover

section AffineUnit

variable (k E : Type) [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E] [NeZero (2:E)]
    {R : Type} [CommRing R] [Nontrivial R] [Algebra k R] [Algebra E R] [Algebra.FiniteType E R]
    (r s : R) (unit : IsUnit s)
local notation "A₀" => deckPairRing k r s
local notation "B₀" => unitDeckSite k r s
local notation "X₀" => unitDeckSource k r s
local notation "Y₀" => unitDeckTarget k r s
local notation "π₀" => unitDeckProjection k r s
local notation "f₀" => Spec.algebraMap E R
local notation "f₁" => Spec.algebraMap E (A₀)

include unit in
/-- One arithmetic model supplies the operator, the stratum for each of
its characteristic roots, and the untwisted point count on the cover. -/
theorem unitChart_weightAndTrace (p e : ℕ) [Fact p.Prime] [CharP E p]
    (card : Fintype.card E = p^e) (hp : 2 ≠ p) (ι : ℚ_[2] →+* ℂ) :
    ∃ D : PhaseDeckOperators k,
      (∀ i z, (D.frobenius i).charpoly.IsRoot z → CompactWeightSource E ι i z) ∧
      (∀ (ψ : AddChar k ℂ) i z, z ∈ D.signedSpectrum ψ i →
        ∃ w : ℤ, w ≤ i ∧ IsAlgebraic ℚ z ∧ ‖z‖ = (Fintype.card E : ℝ)^((w : ℝ)/2)) ∧
      (∀ d : ℕ, topologicalKrullDim (X₀).obj ≤ d → (Nat.card (EtaleSections (f₁)) : ℂ) =
        ∑ i ∈ Finset.range (2*d+1), (-1 : ℂ)^i * LinearMap.trace ℂ _ (D.action i 1 ∘ₗ D.frobenius i)) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing E R
  have two : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : E))).map (algebraMap E R)
  obtain ⟨fin,et⟩ := unitDeckCover_finiteEtale k r s unit two
  let : IsFinite ((B₀).inclusion.map (π₀)) := fin
  let : Etale ((B₀).inclusion.map (π₀)) := et
  let : IsNoetherian (Y₀).obj := isNoetherian_Spec.mpr inferInstance
  have : IsLocallyNoetherian ((B₀).inclusion.obj (Y₀)) := inferInstanceAs (IsLocallyNoetherian (Y₀).obj)
  have : IsLocallyNoetherian (X₀).obj := LocallyOfFiniteType.isLocallyNoetherian ((B₀).inclusion.map (π₀))
  let : IsNoetherian (X₀).obj := { toCompactSpace := inferInstanceAs (CompactSpace (Spec (.of (A₀)))) }
  let : LocallyOfFiniteType (f₀) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have comp : ((B₀).inclusion.map (π₀)) ≫ (f₀) = (f₁) := by
    change (Spec.algebraMap R (A₀)) ≫ (f₀) = (f₁)
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    rfl
  have : LocallyOfFiniteType (f₁) := comp ▸ inferInstanceAs (LocallyOfFiniteType (((B₀).inclusion.map (π₀)) ≫ (f₀)))
  obtain ⟨jY,jX,b,fb,base,sq⟩ := unitDeckCover_arithmeticModels k E r s unit
  let D := unitDeckOperators (k := k) r s jY p e card hp ι
  refine ⟨D,?_,unitDeckOperators_signedWeight (k := k) r s jY p e card hp ι,?_⟩
  · intro i z root
    rw [unitDeckOperators_charpoly] at root
    exact coverPermutationSystem_weightSource (π₀) (f₁) jX (f₀) jY b base sq p e card hp ι i z root
  · intro d dim
    have count := coverPermutationSystem_pointCount (π₀) (f₁) jX (f₀) jY b base sq p e card hp ι d dim
    rw [count]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_one,show ((1 : Module.End ℂ _) ∘ₗ D.frobenius i) = D.frobenius i from one_mul _,
      Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _),unitDeckOperators_charpoly]

end AffineUnit

end DimensionGrowth.Deligne
