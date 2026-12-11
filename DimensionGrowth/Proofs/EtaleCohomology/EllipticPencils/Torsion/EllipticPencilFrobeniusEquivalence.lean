/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilArithmeticFrobenius
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.CategoryTheory.Limits.Comma

/-! Invertibility of geometric Frobenius on the actual compact cohomology
of the pencil, before any finiteness or trace theorem. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (a : X ≅ Y)
local notation "JX" => X.smallEtaleTopology
local notation "JY" => Y.smallEtaleTopology
set_option quotPrecheck false in
local notation "AB" => AddCommGrpCat.{0}

/-- On an isomorphic site the restriction of the constant generators
induces an isomorphism of the sheafifications. -/
instance isoRestrictionConstant_isIso (A : Type*) [Category* A]
    [HasWeakSheafify JX A] [HasWeakSheafify JY A] (M : A) :
    IsIso (isoRestrictionConstant a A M) := by
  let u := openSite a.hom
  let e : X.Etale ≌ Y.Etale := CategoryTheory.Equivalence.mk u (openSite a.inv)
    (isoSiteRoundTrip a).symm (isoSiteRoundTrip a.symm)
  let : u.IsEquivalence := e.isEquivalence_functor
  let : ∀ F : X.Etaleᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F := fun F W ↦ by
    rw [← Functor.hasPointwiseRightKanExtensionAt_iff_of_iso _ _ (u.op.objObjPreimageIso W)]
    infer_instance
  let P := (Functor.const Y.Etaleᵒᵖ).obj M
  let v := (u.pushforwardContinuousSheafificationCompatibility A JX JY).hom.app P
  have eq : isoRestrictionConstant a A M = v := by
    apply Sheaf.hom_ext
    exact (Functor.pushforwardContinuousSheafificationCompatibility_hom_app_hom u A JX JY P).symm
  rw [eq]
  exact NatIso.hom_app_isIso _ _

/-- Restriction along the scheme isomorphism acts bijectively on every
cohomological degree. Both the exact functor on Ext and precomposition
with the specified constant comparison are isomorphisms. -/
theorem isoRestriction_pullback_bijective (F : Sheaf JY AB) (j : ℕ) :
    Function.Bijective (Sheaf.H.pullback (isoRestriction a AB)
      (isoRestrictionConstant a AB (AddCommGrpCat.of (ULift.{0} ℤ))) F j) := by
  let P := isoRestriction a AB
  let c := isoRestrictionConstant a AB (AddCommGrpCat.of (ULift.{0} ℤ))
  let v := ((Abelian.extFunctor.{0} j).map c.op).app (P.obj F)
  have pre := (ConcreteCategory.isIso_iff_bijective v).mp (inferInstance : IsIso v)
  have eq : (fun x : Sheaf.H F j ↦ Sheaf.H.pullback P c F j x) =
      (fun x ↦ v (P.mapExtAddHom _ F j x)) := by
    funext x
    rw [Sheaf.H.pullback_apply, Functor.mapExtAddHom_apply]
    rfl
  change Function.Bijective (fun x ↦ Sheaf.H.pullback P c F j x)
  rw [eq]
  exact pre.comp (P.mapExt_bijective_of_preservesInjectiveObjects _ F j)

variable {S : Scheme.{0}} (f : X ⟶ S) (d : X ≅ X) (over : d.hom ≫ f = f)

/-- The coefficient descent isomorphism follows the cohomological
pullback. Their composite is the original deck endomorphism. -/
instance deckCohomology_isIso (j : ℕ) : IsIso (deckCohomology f d over j) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro G
  let M := (arithmeticPullback f AB).obj G
  let t := (Sheaf.functorH.{0} JX j).map ((deckArithmeticIso f d over AB).hom.app G)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ((ConcreteCategory.isIso_iff_bijective t).mp (inferInstance : IsIso t)).comp
    (isoRestriction_pullback_bijective d M j)

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "π₀" => pencilLineProjection k
local notation "Fr" => pencilLineConstantIso (geometricConstantFrobenius k)
local notation "ov" => pencilLineConstantIso_projection (geometricConstantFrobenius k)

instance arithmeticCompactLevelFrobenius_isIso (n j : ℕ) :
    IsIso (arithmeticCompactLevelFrobenius m d e n j) := by
  let C := parameterCompactification k (fixedSquareDiscriminant m d e)
  let G := (extensionByZero C.j (Level k n)).obj (torsionTwistedDual m d e n k)
  let t := (deckCohomology π₀ (Fr) ov j).app (underlyingAbelian G)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact (ConcreteCategory.isIso_iff_bijective t).mp (inferInstance : IsIso t)

instance arithmeticCompactTowerFrobenius_isIso (j : ℕ) :
    IsIso (arithmeticCompactTowerFrobenius m d e j) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro n
  exact arithmeticCompactLevelFrobenius_isIso m d e n.unop j

/-- Frobenius on the integral limit and its character specialization is a
linear automorphism. Its forward map is the operator in the trace formula. -/
def arithmeticCompactFrobeniusEquiv (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (j : ℕ) :
    arithmeticCompactGroup m d e ι ψ j ≃ₗ[Coeff] arithmeticCompactGroup m d e ι ψ j :=
  (asIso ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).map
    (lim.map (arithmeticCompactTowerFrobenius m d e j)))).toLinearEquiv

@[simp] theorem arithmeticCompactFrobeniusEquiv_toLinearMap (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (j : ℕ) :
    (arithmeticCompactFrobeniusEquiv m d e ι ψ j).toLinearMap =
      arithmeticCompactFrobenius m d e ι ψ j := rfl

end DimensionGrowth.FixedSquareEllipticOpen
