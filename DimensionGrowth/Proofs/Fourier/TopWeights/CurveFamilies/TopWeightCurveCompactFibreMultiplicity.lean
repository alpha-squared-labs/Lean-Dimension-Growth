/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveStalkMultiplicity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIAssembly

/-! On a smooth arithmetic curve carrying a mixed realizable lisse compact
direct image, each integral weight occurs with the same multiplicity in
the geometric compact cohomology of every closed fibre. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical

variable (B : BigEtaleSite.{0}) (U : B.Scheme) (ℓ : ℕ)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (S : B.Scheme), HasWeakSheafify (SmallEtale.topology B S.obj S.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian U.obj] [Fact ℓ.Prime] [ConnectedSpace U.obj]
  {k : Type} [Field k] [Fintype k] (f : U.obj ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
  [IsAffine U.obj]
  (j : CompactificationOf (Over.mk f)) (kbar : Type) [Field kbar] [Algebra k kbar]
  [IsAlgClosure k kbar]
  [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap k kbar))))]
  (p n : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ n)

variable (X : B.Scheme) [IsNoetherian X.obj] (g : X ⟶ U) [LocallyOfFiniteType (B.inclusion.map g)]
  [QuasiCompact (B.inclusion.map g)] [IsSeparated (B.inclusion.map g)] (jg : CompactificationOf (Over.mk (B.inclusion.map g)))
  (G : LAdicSheaf.{0,1} B X ℓ) (r : ℕ)
local notation "R" => LAdicSheaf.higherDirectImageShriekFamily B ℓ g jg G r
local notation "Y" y:arg => (B.inclusion.map g).fiber (y).val
local notation "fY" y:arg => (B.inclusion.map g).fiberToSpecResidueField (y).val
local notation "iY" y:arg h:arg => (ObjectProperty.homMk ((B.inclusion.map g).fiberι (y).val) : B.obj (Y y) h ⟶ X)

omit [AlgebraicGeometry.IsNoetherian U.obj] [ConnectedSpace U.obj] [IsAffine U.obj] [AlgebraicGeometry.IsNoetherian X.obj]
  [IsSeparated (B.inclusion.map g)] in
/-- A closed fibre of a finite-type morphism over a field is noetherian. -/
theorem finiteTypeClosedFibre_isNoetherian (y : closedPoints U.obj) : IsNoetherian (Y y) := by
  have : LocallyOfFiniteType (fY y) := inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd _ _))
  have : QuasiCompact (fY y) := inferInstanceAs (QuasiCompact (Limits.pullback.snd _ _))
  exact isNoetherian_of_locallyOfFiniteType_over_field (k := U.obj.residueField y.val) (fY y)

omit [ConnectedSpace U.obj] [IsAffine U.obj] [SmoothOfRelativeDimension 1 f] [QuasiCompact f] [IsSeparated f] [CharP k p] in
/-- Compact base change identifies the entire rational stalk polynomial
with that of the chosen compactification of the actual closed fibre. -/
theorem compactDirectImage_stalkFibreCharpoly (hℓp : ℓ ≠ p) (y : closedPoints U.obj)
    (hB : B.Contains (Y y)) [Fintype (U.obj.residueField y.val)]
    (Ω : Type) [Field Ω] [Algebra (U.obj.residueField y.val) Ω] [IsAlgClosure (U.obj.residueField y.val) Ω]
    [CharP (U.obj.residueField y.val) p] (m : ℕ) (card : Fintype.card (U.obj.residueField y.val) = p ^ m)
    (J : CompactificationOf (Over.mk (fY y))) :
    letI : AlgebraicGeometry.IsNoetherian (B.obj (Y y) hB).obj := finiteTypeClosedFibre_isNoetherian B U X g y
    ∃ fin : FiniteDimensional ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      (k := U.obj.residueField y.val) B (B.obj (Y y) hB) ℓ (fY y) J Ω (LAdicSheaf.inverseImage (iY y hB) G) r),
    letI := fin
    (LAdicSheaf.rationalStalkFrobenius B U ℓ (R) y.val (finite_residueField f y.val y.property)).charpoly =
      (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (k := U.obj.residueField y.val)
        B (B.obj (Y y) hB) ℓ (fY y) J Ω p m card (LAdicSheaf.inverseImage (iY y hB) G) r).hom.charpoly := by
  have stalk : LAdicSheaf.HigherDirectImageStalkInput (LAdicSheaf.higherDirectImageShriekFamily B ℓ) :=
    LAdicSheaf.higherDirectImageStalkInput_higherDirectImageShriek B ℓ (lowerShriekConstructibilityInput B) (by
      intro S W _ _ a _ _ _ ja k₁ _ _ f₁ _ _ _ j₁ Ω _ _ p₁ e _ _ c
      exact LAdicSheaf.lerayFrobeniusComparison B ℓ a ja f₁ j₁ Ω p₁ e c)
  have : LocallyOfFiniteType (fY y) := inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd _ _))
  have : QuasiCompact (fY y) := inferInstanceAs (QuasiCompact (Limits.pullback.snd _ _))
  have : IsSeparated (fY y) := inferInstanceAs (IsSeparated (Limits.pullback.snd _ _))
  have : IsNoetherian (Y y) := finiteTypeClosedFibre_isNoetherian B U X g y
  let F := LAdicSheaf.inverseImage (iY y hB) G
  let Yb := B.obj (Y y) hB
  have : IsNoetherian Yb.obj := ‹IsNoetherian (Y y)›
  obtain ⟨J₀,same⟩ := stalk k X U g jg f y hB Ω p m card
  have fin := LAdicSheaf.finiteCompactSupportCohomologyInput B ℓ (U.obj.residueField y.val) Ω p m card hℓp Yb (fY y)
  refine ⟨(fin J F r).1,?_⟩
  have := (fin J F r).1
  have := (fin J₀ F r).1
  have eq₀ := @same G r (fin J₀ F r).1
  have eq₁ := LAdicSheaf.charpoly_rationalGeometricCompactlySupportedFrobenius_eq_of_compactification
    (k := U.obj.residueField y.val) (X := Yb) B ℓ (fY y) Ω p m card J₀ J F r
  exact eq₀.trans eq₁

include j kbar hcard in
/-- The rank counts roots with their algebraic multiplicities in the
actual compact fibre Frobenius for any chosen compactification. -/
theorem curveCompactFibre_weightMultiplicity (hℓp : ℓ ≠ p) (x : GeometricPoint U.obj) (ι : ℚ_[ℓ] →+* ℂ)
    (w : ℤ) (hl : (R).IsLisse) (hm : LAdicSheaf.IsPointwiseMixedOfWeightLE B U ℓ f (R) (p ^ n) ι w)
    (hr : LAdicSheaf.IsIotaRealizable B U ℓ f (R) ι) (i : ℤ) :
    ∃ rank : ℕ, ∀ (y : closedPoints U.obj) (hB : B.Contains (Y y)) [Fintype (U.obj.residueField y.val)]
      (Ω : Type) [Field Ω] [Algebra (U.obj.residueField y.val) Ω] [IsAlgClosure (U.obj.residueField y.val) Ω]
      [CharP (U.obj.residueField y.val) p] (m : ℕ) (card : Fintype.card (U.obj.residueField y.val) = p ^ m)
      (J : CompactificationOf (Over.mk (fY y))),
      letI : AlgebraicGeometry.IsNoetherian (B.obj (Y y) hB).obj := finiteTypeClosedFibre_isNoetherian B U X g y
      ∃ fin : FiniteDimensional ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
        (k := U.obj.residueField y.val) B (B.obj (Y y) hB) ℓ (fY y) J Ω (LAdicSheaf.inverseImage (iY y hB) G) r),
      letI := fin
      ((((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (k := U.obj.residueField y.val)
        B (B.obj (Y y) hB) ℓ (fY y) J Ω p m card (LAdicSheaf.inverseImage (iY y hB) G) r).hom.charpoly.map ι).roots.filter
        (fun z ↦ ‖z‖ = ((p ^ n : ℕ) : ℝ) ^ (((residueDegree f y.val : ℤ) * i : ℝ) / 2)))).card = rank := by
  obtain ⟨rank,mult⟩ := curveStalk_weightMultiplicity B U ℓ f j kbar p n hcard hℓp x (R) hl ι w hm hr i
  refine ⟨rank,?_⟩
  intro y hB _ Ω _ _ _ _ m card J
  obtain ⟨fin,eq⟩ := compactDirectImage_stalkFibreCharpoly B U ℓ f p X g jg G r hℓp y hB Ω m card J
  refine ⟨fin,?_⟩
  let count := fun P : Polynomial ℚ_[ℓ] ↦ ((P.map ι).roots.filter (fun z ↦ ‖z‖ =
    ((p ^ n : ℕ) : ℝ) ^ (((residueDegree f y.val : ℤ) * i : ℝ) / 2))).card
  exact (congrArg count eq).symm.trans (mult y)

end DimensionGrowth
