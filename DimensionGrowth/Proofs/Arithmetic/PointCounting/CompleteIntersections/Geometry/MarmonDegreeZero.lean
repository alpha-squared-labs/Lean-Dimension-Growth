/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonCompleteIntersectionConnected
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonGeometricFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.SmallEtaleCohomologyColimit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperHenselianFirstCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GlobalVanishingFromCechVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.FirstVanishing.ConstantAbelianSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleAbelianDerivedFunctors
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE

/-! Degree-zero étale cohomology of smooth positive-dimensional complete
intersections. Every class comes from a homomorphism of constant coefficients.
Étale pullback fixes these classes, in particular for geometric Frobenius. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.EtaleCohomology
namespace DimensionGrowth.Marmon

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} X.smallEtaleTopology AddCommGrpCat.{1}
  have := enoughInjectives_sheaf_smallEtale_objectUniverse X
  exact hasExt_of_enoughInjectives.{1} _
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def constantSheafFullyFaithful (X : Scheme.{0}) [IrreducibleSpace X] :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}).FullyFaithful := by
  let T := Scheme.Etale.mk (𝟙 X)
  have : IrreducibleSpace T.left := inferInstanceAs (IrreducibleSpace X)
  let adj := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{1} (etaleMkIdIsTerminal X)
  have component (A : AddCommGrpCat.{1}) : IsIso (adj.unit.app A) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    dsimp only [adj]
    rw [Stacks.ConstantSheaf.constantSheafAdj_unit_app]
    exact Scheme.bijective_toSheafify_const_app_of_irreducibleSpace_addCommGrpCat A T
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app _
  exact adj.fullyFaithfulLOfIsIsoUnit

/-- Every class of the constant abelian sheaf comes from exactly one
coefficient on the original small étale site. -/
@[no_expose] def constantH0Equiv (X : Scheme.{0}) [IrreducibleSpace X] (M : Type) [AddCommGroup M] :
    Sheaf.H.{1} (etaleConstantSheaf.{0,0} X M) 0 ≃+ M := by
  let C := constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}
  let Z := AddCommGrpCat.of (ULift.{1} ℤ)
  let A := AddCommGrpCat.of (ULift.{1} M)
  let e : (Z ⟶ A) ≃+ (C.obj Z ⟶ C.obj A) :=
    AddEquiv.ofBijective C.mapAddHom ((constantSheafFullyFaithful X).map_bijective Z A)
  exact Ext.addEquiv₀.trans (e.symm.trans ((AddCommGrpCat.uliftZMultiplesAddEquiv A).trans AddEquiv.ulift))

private def constantClass (X : Scheme.{0}) {M : Type} [AddCommGroup M]
    (a : AddCommGrpCat.of (ULift.{1} ℤ) ⟶ AddCommGrpCat.of (ULift.{1} M)) :
    Sheaf.H.{1} (etaleConstantSheaf.{0,0} X M) 0 :=
  Ext.mk₀ ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}).map a)

private theorem constantClass_bijective (X : Scheme.{0}) [IrreducibleSpace X] (M : Type) [AddCommGroup M] :
    Function.Bijective (constantClass X (M := M)) :=
  Ext.addEquiv₀.symm.bijective.comp ((constantSheafFullyFaithful X).map_bijective _ _)

private theorem constantClass_pullback {X Y : Scheme.{0}} (φ : X ⟶ Y) {M : Type} [AddCommGroup M]
    (a : AddCommGrpCat.of (ULift.{1} ℤ) ⟶ AddCommGrpCat.of (ULift.{1} M)) :
    etaleCohomologyMapTo φ ((etaleAbelianInverseImageConstantIso.{0,0} φ).hom.app _) 0 (constantClass Y a) =
      constantClass X a := by
  change ((Ext.mk₀ _).comp ((Ext.mk₀ _).mapExactFunctor (etaleAbelianInverseImage.{0,0} φ))
    (zero_add 0)).comp (Ext.mk₀ _) (add_zero 0) = Ext.mk₀ _
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  congr 1
  have h := (etaleAbelianInverseImageConstantIso.{0,0} φ).hom.naturality a
  simp only [Functor.comp_map] at h
  rw [Category.assoc, h, Iso.app_inv]
  exact Iso.inv_hom_id_app_assoc (etaleAbelianInverseImageConstantIso.{0,0} φ) _ _

/-- The map on ordinary étale cohomology induced by any endomorphism of
an irreducible scheme acts as the identity in degree zero. -/
theorem constantH0_pullback (X : Scheme.{0}) [IrreducibleSpace X] (φ : X ⟶ X) (M : Type) [AddCommGroup M]
    (x : Sheaf.H.{1} (etaleConstantSheaf.{0,0} X M) 0) :
    etaleCohomologyMapTo φ ((etaleAbelianInverseImageConstantIso.{0,0} φ).hom.app _) 0 x = x := by
  obtain ⟨a, rfl⟩ := (constantClass_bijective X M).surjective x
  exact constantClass_pullback φ a

/-- Restriction to an irreducible scheme from an irreducible scheme is an
isomorphism in degree zero for any constant abelian coefficient group. -/
theorem constantH0_restriction_bijective {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (φ : X ⟶ Y) (M : Type) [AddCommGroup M] :
    Function.Bijective (etaleCohomologyRestrictionMap.{0,0,1} φ (etaleConstantSheaf.{0,0} Y M) 0) := by
  let iso := (etaleAbelianInverseImageConstantIso.{0,0} φ).app (AddCommGrpCat.of (ULift.{1} M))
  let f := etaleCohomologyMapTo φ iso.hom 0
  have square : f ∘ constantClass Y = constantClass X := funext (constantClass_pullback φ)
  have onto : Function.Bijective f := (Function.Bijective.of_comp_iff f (constantClass_bijective Y M)).mp
    (square ▸ constantClass_bijective X M)
  change Function.Bijective ((Sheaf.H.map iso.hom 0) ∘
    (etaleCohomologyRestrictionMap.{0,0,1} φ (etaleConstantSheaf.{0,0} Y M) 0)) at onto
  have post : Function.Bijective (Sheaf.H.map iso.hom 0) :=
    Stacks.ExtAdjunction.postcomp_mk₀_bijective_of_isIso iso.hom 0
  exact Function.Bijective.of_comp_left onto post.injective

section Fibre
open MvPolynomial EtaleSiteComparison
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
variable {k : Type} [Field k] {n r : ℕ} (fs : Fin r → Poly k n) (ds : Fin r → ℕ)
    (hom : ∀ i, (fs i).IsHomogeneous (ds i)) (degree : ∀ i, 0 < ds i) (pos : 2 ≤ n-r)
    (dim : affineDim (locus (fun i ↦ geometric (fs i))) = ↑(n-r))
    (small : dimAtMost (singularCI (fun i ↦ geometric (fs i))) 0)
local notation "X" => AlgebraicGeometry.Proj (Katz.quotientPieces (equationsIdeal (Alg k)
  (fun i ↦ geometric (fs i)) ds (fun i ↦ (hom i).map _)))
local notation "sq" => fibreBaseProjection_isPullback (S := Alg k) fs ds hom

include degree pos dim small in
/-- The geometric fibre has the degree-zero cohomology of a point.
For every finite base field the geometric Frobenius fixes every class,
at every binary precision and for arbitrary constant abelian coefficients. -/
theorem smoothCompleteIntersection_frobeniusH0 [Fintype k] (p e : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^e) (M : Type) [AddCommGroup M] :
    Nonempty (Sheaf.H.{1} (etaleConstantSheaf.{0,0} (X) M) 0 ≃+ M) ∧
      ∀ x : Sheaf.H.{1} (etaleConstantSheaf.{0,0} (X) M) 0,
        let φ := baseChangedGeometricFrobenius (sq) p e card
        etaleCohomologyMapTo φ ((etaleAbelianInverseImageConstantIso.{0,0} φ).hom.app _) 0 x = x := by
  have : IsIntegral (X) := smoothCompleteIntersection_integral _ ds degree _ pos dim small
  exact ⟨⟨constantH0Equiv (X) M⟩, constantH0_pullback (X) _ M⟩

end Fibre

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

/-- Degree zero of weak Lefschetz for the original closed immersion of
a smooth positive-dimensional complete intersection into projective space. -/
theorem smoothCompleteIntersection_restrictionH0 {K : Type} [Field K] [IsAlgClosed K] {N r : ℕ}
    (fs : Fin r → Poly K (N+1)) (ds : Fin r → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
    (degree : ∀ i, 0 < ds i) (pos : 2 ≤ N+1-r)
    (dim : affineDim (locus fs) = ↑(N+1-r)) (small : dimAtMost (singularCI fs) 0)
    (M : Type) [AddCommGroup M] :
    Function.Bijective (etaleCohomologyRestrictionMap.{0,0,1} (fibreInclusion fs ds hom)
      (etaleConstantSheaf.{0,0} _ M) 0) := by
  have : IsIntegral (AlgebraicGeometry.Proj (Katz.quotientPieces (equationsIdeal K fs ds hom))) :=
    smoothCompleteIntersection_integral fs ds degree hom pos dim small
  have : IrreducibleSpace (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (N+1)) K)) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.irreducibleSpace_proj K N
  exact constantH0_restriction_bijective _ M
end DimensionGrowth.Marmon
