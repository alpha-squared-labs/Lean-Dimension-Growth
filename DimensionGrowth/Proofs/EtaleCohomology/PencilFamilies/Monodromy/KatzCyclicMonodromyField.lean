/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperOpenMonodromy
public import Mathlib.FieldTheory.Galois.Infinite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.GaloisTrivializationExists

/-! The exact finite Galois extension cut out by each cyclic proper
row at the common geometric generic point of the pencil. -/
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

/-- An open subgroup fixes the entire finite-type row at once. -/
theorem cyclicRowKernel_isOpen (m q : ℕ) : IsOpen ((ρ m q).ker : Set (GeometricGroup K)) := by
  let unibranch := puncturedLine_unibranch K (v)
  let triv := trivializedByPointedGaloisCovers unibranch (point) (Λ m)
  let N := (monodromyFTLCFunctor («Λ» := Λ m) unibranch triv).obj
    ⟨row m q, ((properLine_towerPrincipalLisse f 2).choose_spec.2 m q).2⟩
  obtain ⟨H, _, op, fixed⟩ :=
    Stacks.GroupCohomology.exists_isOpen_normal_subgroup_ρ_eq_one_finiteType (Λ m) (EtaleFundamentalGroup (U) (point)) N
  apply Subgroup.isOpen_mono (H₁ := H.comap (π).toMonoidHom)
  · intro σ hσ
    exact fixed _ hσ
  · exact op.preimage (π).continuous

/-- This finite Galois subfield of the original separable closure has
fixing group exactly the kernel of the geometric row action. -/
def cyclicRowMonodromyField (m q : ℕ) : FiniteGaloisIntermediateField (RatFunc K) (GenericPoint K) := by
  let H := (ρ m q).ker
  have op := cyclicRowKernel_isOpen f m q
  let C : ClosedSubgroup (GeometricGroup K) := ⟨H, H.isClosed_of_isOpen op⟩
  let E := IntermediateField.fixedField H
  have fix : E.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField C
  have props := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).mp
    (by rw [fix]; exact ⟨op, inferInstanceAs (ρ m q).ker.Normal⟩)
  exact { toIntermediateField := E, finiteDimensional := props.1, isGalois := props.2 }

theorem cyclicRowMonodromyField_fixing (m q : ℕ) :
    (cyclicRowMonodromyField f m q).toIntermediateField.fixingSubgroup = (ρ m q).ker := by
  let H := (ρ m q).ker
  exact InfiniteGalois.fixingSubgroup_fixedField
    (⟨H, H.isClosed_of_isOpen (cyclicRowKernel_isOpen f m q)⟩ : ClosedSubgroup (GeometricGroup K))

open scoped IntermediateField in
/-- An exponent prime to p on the generic cyclic row forces the degree of
its exact monodromy extension to be prime to p as well. -/
theorem cyclicRowMonodromyField_degree_primeTo (m q p : ℕ) [Fact p.Prime]
    (power : ∃ e : ℕ, p.Coprime e ∧ ∀ σ : GeometricGroup K, (ρ m q) (σ^e) = 1) :
    p.Coprime (Module.finrank (RatFunc K) (cyclicRowMonodromyField f m q)) := by
  let E := cyclicRowMonodromyField f m q
  obtain ⟨e,he,fixes⟩ := power
  rw [← IsGalois.card_aut_eq_finrank]
  apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
  intro divides
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := Gal(E/RatFunc K)) p divides
  obtain ⟨σ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (GenericPoint K) g
  have mem : σ^e ∈ E.toIntermediateField.fixingSubgroup := by
    rw [cyclicRowMonodromyField_fixing]
    exact fixes σ
  rw [← E.toIntermediateField.restrictNormalHom_ker] at mem
  have kills : (AlgEquiv.restrictNormalHom E σ)^e = 1 := (map_pow _ _ _).symm.trans mem
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp he) (hg ▸ orderOf_dvd_of_pow_eq_one kills)

/-- The geometric action needed by the pencil criterion is trivial
precisely when each of its exact monodromy fields has degree one. -/
theorem cyclicGenericAction_iff_monodromyDegree (d : ℕ) :
    CyclicGenericAction f d ↔ ∀ m q : ℕ, d ≤ q →
      Module.finrank (RatFunc K) (cyclicRowMonodromyField f m q) = 1 := by
  constructor
  · intro h m q hq
    apply IntermediateField.finrank_eq_one_iff.mpr
    change IntermediateField.fixedField (ρ m q).ker = ⊥
    have ker : (ρ m q).ker = ⊤ := top_unique (fun σ _ ↦ h m q hq σ)
    rw [ker, InfiniteGalois.fixedField_bot]
  · intro h m q hq σ
    have eq := IntermediateField.finrank_eq_one_iff.mp (h m q hq)
    have ker := cyclicRowMonodromyField_fixing f m q
    rw [eq, IntermediateField.fixingSubgroup_bot] at ker
    exact (show σ ∈ (ρ m q).ker from ker ▸ Subgroup.mem_top σ)

end Principal
end DimensionGrowth.Katz
