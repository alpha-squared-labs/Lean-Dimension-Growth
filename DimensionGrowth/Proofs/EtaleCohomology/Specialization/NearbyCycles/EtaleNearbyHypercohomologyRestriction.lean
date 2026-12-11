/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleVanishingHypercohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! SGA 7 I, Exposé I, 2.1–2.2. Restriction of the generic adjunction
unit to the closed fibre gives the actual global specialization. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory HomologicalComplex
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections EtaleSpecialization
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R] {X Z U : Scheme.{0}} (i : Z ⟶ X) (m : ℤ)
local notation "M" => ModuleCat.{0} R
local notation "Sh" Y:arg => Sheaf (Scheme.smallEtaleTopology Y) M
local notation "unitSheaf" Y:arg => (constantSheaf (Scheme.smallEtaleTopology Y) M).obj (ModuleCat.of R R)
local notation "P" => arithmeticPullback i M
local notation "A" Y:arg => (singleFunctor (Sh Y) m).obj (unitSheaf Y)
local notation "pullComplex" => (P).mapHomologicalComplex (.up ℤ)
local instance : PreservesFiniteLimits (P) := pullback_finiteLimits i

private def constantSourceIso : (P).mapDerivedCategory.obj (A X) ≅ A Z :=
  ((P).mapDerivedCategorySingleFunctor m).app (unitSheaf X) ≪≫
    (singleFunctor (Sh Z) m).mapIso (arithmeticPullbackConstant M i (ModuleCat.of R R))

/-- Restriction of module hypercohomology along any scheme morphism,
in the derived Hom convention used by the global specialization. -/
def hypercohomologyRestriction (K : CochainComplex (Sh X) ℤ) :
    (A X ⟶ Q.obj K) →+ (A Z ⟶ Q.obj ((pullComplex).obj K)) where
  toFun h := (constantSourceIso (R := R) i m).inv ≫ (P).mapDerivedCategory.map h ≫
    (P).mapDerivedCategoryFactors.hom.app K
  map_zero' := by simp
  map_add' _ _ := by simp [Preadditive.comp_add,Preadditive.add_comp]

/-- Restriction commutes with every morphism of the complexes whose
hypercohomology is being computed. -/
theorem hypercohomologyRestriction_natural {K L : CochainComplex (Sh X) ℤ} (u : K ⟶ L)
    (h : A X ⟶ Q.obj K) :
    hypercohomologyRestriction i m L (h ≫ Q.map u) =
      hypercohomologyRestriction i m K h ≫ Q.map ((pullComplex).map u) := by
  change _ ≫ (P).mapDerivedCategory.map (h ≫ Q.map u) ≫ _ = (_ ≫ _ ≫ _) ≫ _
  rw [Functor.map_comp]
  simp only [Category.assoc,Functor.mapDerivedCategoryFactors_hom_naturality]

variable (j : U ⟶ X)

/-- The global adjunction unit on the total space, before restriction
to the special member, on the resolution defining nearby cycles. -/
def genericAdjunctionUnit (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :
    (CochainComplex.singleFunctor (Sh X) 0).obj F ⟶
      directImageComplex j ((arithmeticPullback j M).obj F) :=
  (extendSingleIso ComplexShape.embeddingUpNat F 0 0 rfl).inv ≫ extendMap (unitNat j F) _

/-- The specialization square on hypercohomology commutes before any
proper-base-change bijectivity theorem is used. -/
theorem hypercohomologyRestriction_specialization (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (h : A X ⟶ Q.obj ((CochainComplex.singleFunctor (Sh X) 0).obj F)) :
    hypercohomologyRestriction i m _ (h ≫ Q.map (genericAdjunctionUnit j F)) =
      globalSpecialization j i F m (hypercohomologyRestriction i m _ h ≫
        Q.map ((singleMapHomologicalComplex (P) (.up ℤ) 0).hom.app F)) := by
  rw [hypercohomologyRestriction_natural]
  unfold globalSpecialization specialization
  simp [Functor.map_comp,Category.assoc,genericAdjunctionUnit]

end DimensionGrowth.EtaleNearbyCycles
