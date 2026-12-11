/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzFiniteDirectImageLisse
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzCyclicDirectImageComparison
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzCoefficientTowerDevissage
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.AbelianWeakSerre
import StacksFrontier.CategoryTheory.Abelian.SerreClass.WeakInverseImage

/-! On the parameter line of a proper pencil one nonempty principal
open supports all the finite levels of all its ℓ-adic direct images. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.ConstantSheaf Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
open EtaleSpecialization EtaleCompactSections
attribute [local instance] EndpointOrthogonality.largeSheafify EndpointOrthogonality.largeInjectives EndpointOrthogonality.liftLimits EndpointOrthogonality.liftColimits EndpointOrthogonality.liftAdditive
  etaleAbelianInverseImage_preservesFiniteLimits moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (Polynomial K))) [IsProper f]
  (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Y" => Spec (CommRingCat.of (Polynomial K))
local notation "U" D:arg => (Spec (CommRingCat.of (Localization.Away D)) : Scheme.{0})
local notation "j" D:arg => Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Localization.Away D)))
local notation "M" => ModuleCat.{0} ℤ_[ℓ]
local notation "Ab" => AddCommGrpCat.{1}
local notation "liftAb" => sheafCompose (Y).smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}
local notation "forgetAb" => sheafCompose (Y).smallEtaleTopology (forget₂ (M) AddCommGrpCat.{0})
local notation "T" n:arg i:arg => (directImageTower ℓ f i).obj (op n)
local notation "m" n:arg => ℓ^(n+1)
local notation "Λ" n:arg => ZMod (m n)
local notation "F" n:arg i:arg => ((Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} (Λ n) f).rightDerived i).obj
  ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} (Λ n))).obj (ModuleCat.of (Λ n) (ULift.{1} (Λ n))))
local notation "restrict" D:arg => etaleAbelianInverseImage.{0,0} (j D)

local instance (Z : Scheme.{0}) (W : Z.Etale) : HasWeakSheafify (Z.smallEtaleTopology.over W) (Ab) :=
  letI := GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} (Z.smallEtaleTopology.over W)
  inferInstance
local instance (Z : Scheme.{0}) (W : Z.Etale) (R : Type) [Ring R] :
    HasWeakSheafify (Z.smallEtaleTopology.over W) (ModuleCat.{1} R) :=
  letI := hasSheafify_over_moduleCat.{1,0,0,1} Z.smallEtaleTopology R W
  inferInstance

omit [IsProper f] in
/-- An open supporting all the residual direct images supports every coefficient precision. -/
theorem properLine_towerLisse_of_residue (D : Polynomial K)
    (lisse : ∀ i : ℕ, IsFiniteTypeLocallyConstant.{1,0,1,0} (Λ 0) (U D).smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (Λ 0) (j D)).obj (F 0 i))) : ∀ n i : ℕ,
    IsFiniteLocallyConstant (U D).smallEtaleTopology ((restrict D).obj ((liftAb).obj (underlyingAbelian (T n i)))) ∧
    IsFiniteTypeLocallyConstant.{1,0,1,0} (Λ n) (U D).smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (Λ n) (j D)).obj (F n i)) := by
  let P := isFiniteLocallyConstantAbelianSheaf.{0,1,0} (U D).smallEtaleTopology
  have : P.IsWeakSerreClass := isWeakSerreClass_isFiniteLocallyConstantAbelianSheaf.{0,1,0} _
  let H := (forgetAb) ⋙ (liftAb) ⋙ (restrict D)
  have := EndpointOrthogonality.forgetSheafHomology («Λ» := ℤ_[ℓ]) (Y)
  have : PreservesFiniteColimits (forgetAb) := Functor.preservesFiniteColimits_of_preservesHomology _
  have : PreservesFiniteLimits (forgetAb) := Functor.preservesFiniteLimits_of_preservesHomology _
  have : (restrict D).IsLeftAdjoint := etaleAbelianInverseImage_isLeftAdjoint.{0,0} (j D)
  have : (P.inverseImage H).IsWeakSerreClass := inferInstanceAs (P.inverseImage ((forgetAb) ⋙ (liftAb) ⋙ (restrict D))).IsWeakSerreClass
  let e (n i : ℕ) := (restrict D).mapIso (directImageTower_cyclicIso ℓ f i n)
  have first (i : ℕ) : (P.inverseImage H) (T 0 i) :=
    isFiniteLocallyConstant_congr _ (e 0 i).symm (hF := (cyclicDirectImage_lisse_iff f (j D) (m 0) i).mp (lisse i))
  have all := directImageTower_of_residue ℓ f (P.inverseImage H) first
  refine fun n i ↦ ⟨all n i,?_⟩
  exact (cyclicDirectImage_lisse_iff f (j D) (m n) i).mpr
    (isFiniteLocallyConstant_congr _ (e n i) (hF := all n i))

/-- Local constancy of the original finite direct-image sheaves on a
single open, independent of precision and cohomological degree. -/
theorem properLine_towerPrincipalLisse : ∃ D : Polynomial K, D ≠ 0 ∧ ∀ n i : ℕ,
    IsFiniteLocallyConstant (U D).smallEtaleTopology ((restrict D).obj ((liftAb).obj (underlyingAbelian (T n i)))) ∧
    IsFiniteTypeLocallyConstant.{1,0,1,0} (Λ n) (U D).smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (Λ n) (j D)).obj (F n i)) := by
  obtain ⟨D,nz,lisse⟩ := properLine_principalLisse f (m 0)
  exact ⟨D,nz,properLine_towerLisse_of_residue f ℓ D lisse⟩

end DimensionGrowth.Katz
