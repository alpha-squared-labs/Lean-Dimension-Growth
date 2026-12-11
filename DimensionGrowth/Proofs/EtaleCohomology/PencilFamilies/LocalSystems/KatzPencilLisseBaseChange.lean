/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzPencilLisseTower
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzCyclicProperBaseChange

/-! The arithmetic open and the cohomological cutoff of the entire
pencil tower can be chosen before extending the field of parameters. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.ConstantSheaf Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
open EtaleSpecialization EtaleCompactSections
attribute [local instance] moduleCat_hasLimitsOfSize EndpointOrthogonality.liftAdditive
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (Polynomial K))) [IsProper f]
  (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Y" => Spec (CommRingCat.of (Polynomial K))
local notation "U" D:arg => (Spec (CommRingCat.of (Localization.Away D)) : Scheme.{0})
local notation "j" D:arg => Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Localization.Away D)))
local notation "m" n:arg => ℓ^(n+1)
local notation "Λ" n:arg => ZMod (m n)
local notation "T" n:arg i:arg => (directImageTower ℓ f i).obj (op n)
local notation "cyclic" h:arg Z:arg n:arg i:arg => ((Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} (Λ n) h).rightDerived i).obj
  ((constantSheaf (Scheme.smallEtaleTopology Z) (ModuleCat.{1} (Λ n))).obj (ModuleCat.of (Λ n) (ULift.{1} (Λ n))))
local instance (Z : Scheme.{0}) (W : Z.Etale) (R : Type) [Ring R] :
    HasWeakSheafify (Z.smallEtaleTopology.over W) (ModuleCat.{1} R) :=
  letI := hasSheafify_over_moduleCat.{1,0,0,1} Z.smallEtaleTopology R W
  inferInstance

/-- Every base change into the arithmetic principal open has lisse
higher direct images of its own constant cyclic coefficients. The open
is chosen before the new base, the coefficient precision, and the degree. -/
theorem properLine_universalTowerLisse : ∃ D : Polynomial K, D ≠ 0 ∧
    ∀ {Z X' : Scheme.{0}} (h : Z ⟶ U D) (g' : X' ⟶ X) (f' : X' ⟶ Z),
      IsPullback g' f' f (h ≫ j D) → ∀ n i : ℕ,
        IsFiniteTypeLocallyConstant.{1,0,1,0} (Λ n) Z.smallEtaleTopology (cyclic f' X' n i) := by
  obtain ⟨D,nz,lisse⟩ := properLine_towerPrincipalLisse f ℓ
  refine ⟨D,nz,fun h g' f' sq n i ↦ ?_⟩
  let e := ((etaleModuleInverseImageCompIso.{0,0} (Λ n) h (j D)).app (cyclic f X n i)).symm ≪≫
    cyclicProperBaseChangeIso f (h ≫ j D) g' f' sq (m n) i
  exact isFiniteTypeLocallyConstant_congr _ _ e (finiteTypeLisse_inverseImage h (Λ n) _ (lisse n i).2)

private theorem zero_iff_map {A B : Type*} [Category* A] [Category* B] [HasZeroMorphisms A] [HasZeroMorphisms B]
    (F : A ⥤ B) [F.Faithful] [F.PreservesZeroMorphisms] (V : A) : IsZero V ↔ IsZero (F.obj V) := by
  simp only [IsZero.iff_id_eq_zero,← F.map_id,F.map_eq_zero_iff]

/-- A single bound on the original parameter line kills every finite
precision of the small adic tower and of the cyclic module direct images. -/
theorem properLine_towerEventuallyZero : ∃ N : ℕ, ∀ i, N < i → ∀ n : ℕ,
    IsZero (T n i) ∧ IsZero (cyclic f X n i) := by
  let A := sheafCompose (Y).smallEtaleTopology (forget₂ (ModuleCat.{0} ℤ_[ℓ]) AddCommGrpCat.{0}) ⋙
    sheafCompose (Y).smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}
  have same (n i : ℕ) : IsZero (T n i) ↔ IsZero (cyclic f X n i) := by
    let B := etaleModuleForgetAb.{0,0} (Λ n) (Y)
    let e := directImageTower_cyclicIso ℓ f i n ≪≫ (cyclicDirectImageForgetIso f (m n) i).symm
    exact (zero_iff_map A _).trans ((Iso.isZero_iff e).trans (zero_iff_map B _).symm)
  obtain ⟨N,hN⟩ := properLine_eventuallyZero f (m 0)
  refine ⟨N,fun i hi n ↦ ?_⟩
  have hz := directImageTower_zero_of_residue ℓ f i ((same 0 i).mpr (hN i hi)) n
  exact ⟨hz,(same n i).mp hz⟩

end DimensionGrowth.Katz
