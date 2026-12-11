/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzCyclicOpenRows
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveGenericPoint
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.DescentSheafExactness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.GaloisTrivializationExists

/-! Geometric monodromy of the untwisted cyclic proper rows on one
principal open. Both the open and its geometric generic point can be
chosen from the projection alone, before choosing a character. -/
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

/-- Triviality on the geometric fibre functor of a locally constant
finite type module sheaf implies constancy over the original finite
coefficient ring, including modules with torsion. -/
theorem finiteConstant_of_trivialAction {U : Scheme.{0}} [IrreducibleSpace U] (hU : IsGeometricallyUnibranch U)
    (x : GeometricPoint U) (R : Type) [CommRing R] (F : EtaleModules.{0,0} R U) (lc : ftlcProperty U R F)
    (fixed : ∀ σ, ((monodromyAction x).obj F.obj).ρ σ = 1) :
    ∃ M : ModuleCat.{1} R, Module.Finite R M ∧ Nonempty (F ≅ (constantSheaf U.smallEtaleTopology _).obj M) := by
  obtain ⟨A,V,hV,⟨e⟩⟩ := trivializedByPointedGaloisCovers hU x R F lc
  let G := A.etaleGaloisCovering hU
  have : ConnectedSpace G.cover.left := A.connectedSpace
  let M := F.obj.obj (op G.cover)
  have fin : Module.Finite R M := Module.Finite.equiv (e.sectionsEquiv hU)
  obtain ⟨α⟩ := G.nonempty_iso_descentSheaf e
  have acts (τ : Aut A.obj) : G.sectionsRepresentation F τ = 1 := by
    ext v
    obtain ⟨σ,hσ⟩ := surjective_galoisAut A τ⁻¹
    have eq : (((monodromyAction x).obj F.obj).ρ σ).asHom.hom (e.monodromyEquiv hU v) =
        e.monodromyEquiv hU (F.obj.map ((finiteEtaleToEtale U).map (galoisAutHom x σ A)).op v) :=
      monodromyAction_ρ_ι_apply F.obj σ (op A) v
    apply (e.monodromyEquiv hU).injective
    change e.monodromyEquiv hU (F.obj.map (G.actHom τ⁻¹).op v) = e.monodromyEquiv hU v
    rw [← hσ]
    rw [fixed σ] at eq
    exact eq.symm
  obtain ⟨β⟩ := G.nonempty_descentSheaf_iso_constantSheaf M (G.sectionsRepresentation F) acts
  exact ⟨M,fin,⟨α ≪≫ β⟩⟩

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

/-- The action to test is that of the absolute Galois group of the
original rational function field on the positive cyclic precisions.
All actions are taken at the same geometric generic point. -/
def CyclicGenericAction (d : ℕ) : Prop :=
  ∀ m q : ℕ, d ≤ q → ∀ σ : GeometricGroup K,
    ((monodromyAction (curveGeometricGenericPoint K (v))).obj (row m q).obj).ρ
      (curveGenericMonodromy K (v) σ) = 1

/-- The generic action accounts for all the monodromy on the principal
open supporting the entire untwisted tower. -/
theorem cyclicConstant_of_genericAction {d : ℕ} (act : CyclicGenericAction f d) (m q : ℕ) (hq : d ≤ q) :
    ∃ V : ModuleCat.{1} (Λ m), Module.Finite (Λ m) V ∧ Nonempty ((row m q) ≅ (constantSheaf (U).smallEtaleTopology _).obj V) := by
  apply finiteConstant_of_trivialAction (puncturedLine_unibranch K (v)) (curveGeometricGenericPoint K (v))
    (Λ m) (row m q) (((properLine_towerPrincipalLisse f 2).choose_spec.2 m q).2)
  intro τ
  obtain ⟨σ,rfl⟩ := curveGenericMonodromy_surjective K (v) τ
  exact act m q hq σ

/-- The closed complement of the simultaneous lisse open is finite over
the parameter field, with its hypersurface scheme structure. -/
theorem cyclicPrincipalBoundary : ∃ (Z : Scheme.{0}) (i : Z ⟶ Spec (.of (Polynomial K))),
    IsClosedImmersion i ∧ IsFinite (i ≫ Spec.algebraMap K (Polynomial K)) ∧
    Set.range (j).base = (Set.range i.base)ᶜ := by
  let I : Ideal (Polynomial K) := Ideal.span {(D)}
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : Module.Finite K (Polynomial K ⧸ I) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux (properLine_towerPrincipalLisse f 2).choose_spec.1)
  have h : IsFinite (Spec.algebraMap K (Polynomial K ⧸ I)) := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  refine ⟨_,i,inferInstance,?_,?_⟩
  · dsimp only [i,Spec.algebraMap]
    rw [← Spec.map_comp]
    exact h
  · change Set.range (PrimeSpectrum.comap (algebraMap (Polynomial K) (Localization.Away (D)))) =
      (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)))ᶜ
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (D)) (D),PrimeSpectrum.basicOpen_eq_zeroLocus_compl,
      range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
    exact congrArg (fun Z : Set (PrimeSpectrum (Polynomial K)) ↦ Zᶜ) (PrimeSpectrum.zeroLocus_span ({(D)} : Set (Polynomial K))).symm
end Principal

open MvPolynomial
variable {k : Type} [Field k] [Fintype k] {n : ℕ} (Q F : Poly k (n+1)) (w : Vec k n)
    (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Ω" => Alg k
local notation "P₀" => quadricCubic (geometric Q) (geometric F) (extendVec (algebraMap k (Ω)) w) (hq.map _) (hf.map _)

theorem geometricOpen_of_cyclicGenericAction (b : ℕ) (act : CyclicGenericAction (P₀).projection (n-2+b)) :
    GeometricPencilOpen Q F w hq hf ι ψ b := by
  let f := (P₀).projection
  let D := (properLine_towerPrincipalLisse f 2).choose
  let j := Spec.algebraMap (Polynomial (Ω)) (Localization.Away D)
  have : IsDomain (Localization.Away D) := Localization.Away.isDomain (properLine_towerPrincipalLisse f 2).choose_spec.1
  obtain ⟨Z,i,closed,fin,bd⟩ := cyclicPrincipalBoundary f
  refine ⟨Z,_,i,j,closed,fin,IsOpenImmersion.of_isLocalization D,inferInstance,bd,?_⟩
  intro m q bound
  let R := ZMod (2^(m+1))
  obtain ⟨V,hV,⟨iso⟩⟩ := cyclicConstant_of_genericAction f act m q bound
  exact finiteConstantOrderRow_of_cyclic f j q ι ψ m V
    ((etaleModuleInverseImage.{0,0} R j).mapIso (properRowUnitIso f q R).symm ≪≫ iso)

/-- Only the untwisted cyclic action remains in the conclusions for the
admissible original pencils. -/
def PencilGenericActionInRange (ι : Coeff →+* ℂ) : Prop :=
  ∀ n, 4 ≤ n → n ≤ 6 → ∃ p₀ : ℕ, ∀ b ≤ n-3,
    ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k → ∀ (_odd : ringChar k ≠ 2)
      (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
      (ψ : AddChar k ℂ) (c : ComplexWittCharacter (ι.comp (algebraMap ℚ_[2] Coeff)) ψ), ψ ≠ 1 → v ≠ 0 →
      let P := quadricCubic Q F v hq hf
      (∀ z : Alg k, P.memberGeometry z (n-3) b) → P.specializationRange (n-2+b) → PencilTwistControl P c →
      CyclicGenericAction (quadricCubic (geometric Q) (geometric F) (extendVec (algebraMap k (Alg k)) v)
        (hq.map _) (hf.map _)).projection (n-2+b)

theorem pencilChartInRange_of_genericAction (h : PencilGenericActionInRange ι) : PencilChartVanishingInRange ι := by
  apply pencilChartInRange_of_open
  intro n lo hi
  obtain ⟨N,H⟩ := h n lo hi
  refine ⟨N,?_⟩
  intro b cap k _ _ large odd Q F v hq hf ψ c nt nv P geom sp ctl
  exact geometricOpen_of_cyclicGenericAction Q F v hq hf ι ψ b (H b cap k large odd Q F v hq hf ψ c nt nv geom sp ctl)
end DimensionGrowth.Katz
