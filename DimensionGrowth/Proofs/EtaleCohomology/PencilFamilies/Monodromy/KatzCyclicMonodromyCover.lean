/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzCyclicMonodromyField
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveGenericDescent
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TransitiveFiberConnected
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GeometricFibreDegree

/-! A connected finite étale cover of the same principal open realizing
the regular action of the exact Galois group of a pencil row. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
open EtaleCompactSections ProjectivePencil BettiPhaseGraph EllipticArtinSchreier DimensionGrowth.Fourier Stacks.ConstantSheaf
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  Sheaf.monoidalCategory isMonoidal_W_etaleModules
attribute [local instance 2000] IrreducibleSpace.connectedSpace
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped IntermediateField

/-- When the absolute Galois action on a finite Galois extension descends
to the open curve, its regular action gives a connected finite étale cover. -/
theorem exists_connectedCover_of_fixingSubgroup {K : Type} [Field K]
    {U : Scheme.{0}} (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j] [IrreducibleSpace U]
    (E : FiniteGaloisIntermediateField (RatFunc K) (GenericPoint K))
    (extendsToOpen : (curveGenericMonodromy K j).toMonoidHom.ker ≤ E.toIntermediateField.fixingSubgroup) :
    ∃ (Y : FiniteEtaleOver U) (e : (finiteEtaleFiberFunctor (curveGeometricGenericPoint K j)).obj Y ≃ Gal(E/RatFunc K)),
      ConnectedSpace Y.left ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank Y.hom (Module.finrank (RatFunc K) E) ∧
      ∀ (σ : GeometricGroup K) y,
        e (curveGenericMonodromy K j σ • y) = AlgEquiv.restrictNormalHom E σ * e y := by
  let x := curveGeometricGenericPoint K j
  let π := (curveGenericMonodromy K j).toMonoidHom
  let res : GeometricGroup K →* Gal(E/RatFunc K) := AlgEquiv.restrictNormalHom E
  have eqKer : res.ker = E.toIntermediateField.fixingSubgroup := E.toIntermediateField.restrictNormalHom_ker
  let eπ := QuotientGroup.quotientKerEquivOfSurjective π (curveGenericMonodromy_surjective K j)
  have ker : π.ker ≤ res.ker := eqKer ▸ extendsToOpen
  let τ := (QuotientGroup.lift π.ker res ker).comp eπ.symm.toMonoidHom
  have fac (σ) : τ (π σ) = res σ := by
    change QuotientGroup.lift π.ker res ker (eπ.symm (π σ)) = res σ
    rw [← show eπ (QuotientGroup.mk σ) = π σ from rfl, eπ.symm_apply_apply]
    rfl
  let : MulAction (EtaleFundamentalGroup U x) Gal(E/RatFunc K) := MulAction.compHom _ τ
  have stabilizers (a : Gal(E/RatFunc K)) : IsOpen (MulAction.stabilizer (EtaleFundamentalGroup U x) a : Set (EtaleFundamentalGroup U x)) := by
    apply (curveGenericMonodromy_isQuotientMap K j).isOpen_preimage.mp
    have eq : (curveGenericMonodromy K j) ⁻¹' (MulAction.stabilizer (EtaleFundamentalGroup U x) a : Set (EtaleFundamentalGroup U x)) =
        (res.ker : Set _) := by
      ext σ
      change τ (π σ) * a = a ↔ res σ = 1
      rw [fac, mul_eq_right]
    rw [eq, eqKer]
    exact (InfiniteGalois.isOpen_iff_finite E.toIntermediateField).mpr E.finiteDimensional
  obtain ⟨Y,e,he⟩ := exists_finiteEtaleOver_fiber_equiv x Gal(E/RatFunc K) stabilizers
  have action (σ : GeometricGroup K) y : e (π σ • y) = res σ * e y := by
    rw [he]
    change τ (π σ) * e y = res σ * e y
    rw [fac]
  have rank := isFiniteLocallyFreeOfRank_natCard_finiteEtaleFiber x Y
  rw [Nat.card_congr e, IsGalois.card_aut_eq_finrank] at rank
  refine ⟨Y,e,?_,rank,action⟩
  apply connectedSpace_left_of_exists_smul_eq (y := e.symm 1)
  intro z
  obtain ⟨σ,hσ⟩ := AlgEquiv.restrictNormalHom_surjective (GenericPoint K) (e z)
  exact ⟨π σ,e.injective (by rw [action, e.apply_symm_apply, mul_one]; exact hσ)⟩

section Principal
variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (.of (Polynomial K))) [IsProper f]
local notation "D" => (properLine_towerPrincipalLisse f 2).choose
local notation "U" => (Spec (.of (Localization.Away (D))) : Scheme.{0})
local notation "j" => Spec.algebraMap (Polynomial K) (Localization.Away (D))
local notation "v" => (j) ≫ parameterLineChart K
local notation "Λ" m:arg => ZMod (2^(m+1))
local notation "row" m:arg q:arg => (etaleModuleInverseImage.{0,0} (Λ m) (j)).obj (rightDerivedConstantUnit f q (Λ m))
local instance : IsDomain (Localization.Away (D)) := Localization.Away.isDomain (properLine_towerPrincipalLisse f 2).choose_spec.1
local instance : IsOpenImmersion (j) := IsOpenImmersion.of_isLocalization (D)
local instance (W : (U).Etale) (R : Type) [Ring R] :
    HasWeakSheafify ((U).smallEtaleTopology.over W) (ModuleCat.{1} R) := by
  let := hasSheafify_over_moduleCat.{1,0,0,1} (U).smallEtaleTopology R W
  infer_instance


local notation "point" => curveGeometricGenericPoint K (v)
local notation "π" => curveGenericMonodromy K (v)
local notation "ρ" m:arg q:arg => (((monodromyAction (point)).obj (row m q).obj).ρ.comp (π).toMonoidHom)


/-- The regular generic fibre of this connected cover detects precisely
the elements acting nontrivially on the original untwisted cyclic row. -/
theorem exists_cyclicRowMonodromyCover (m q : ℕ) :
    let E := cyclicRowMonodromyField f m q
    ∃ (Y : FiniteEtaleOver (U)) (e : (finiteEtaleFiberFunctor (point)).obj Y ≃ Gal(E/RatFunc K)),
      ConnectedSpace Y.left ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank Y.hom (Module.finrank (RatFunc K) E) ∧
      ∀ (σ : GeometricGroup K) y,
        e ((π) σ • y) = AlgEquiv.restrictNormalHom E σ * e y := by
  apply exists_connectedCover_of_fixingSubgroup (v)
  rw [cyclicRowMonodromyField_fixing]
  intro σ hσ
  change ((monodromyAction (point)).obj (row m q).obj).ρ ((π) σ) = 1
  rw [show (π) σ = 1 from hσ, map_one]

end Principal
end DimensionGrowth.Katz
