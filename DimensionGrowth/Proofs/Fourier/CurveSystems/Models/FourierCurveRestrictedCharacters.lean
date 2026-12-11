/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveScalarRanks
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveLowerConductor
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedCharacterEuler
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierCoefficientVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.MatrixContinuousModuleScalarSplitting

/-! Restriction to a smaller finite coefficient field of a geometric Artin–Schreier
character. Its compact ranks are computed on the original punctured line. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module MeasureTheory
open scoped Classical ENNReal
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier EtaleLinearHom EtaleCompactSections ArtinSchreierTwist ArtinSchreierInfinity
open Stacks.EtaleCohomology Stacks.GroupCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section Scalars
variable (R : Type) {S : Type} [Field R] [Field S] [Algebra R S] {V : Type} [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    [Finite S] [Finite R] {K : Type} [Field K] {U : Scheme.{0}} [IrreducibleSpace U]
    {j : U ⟶ binaryProjectiveLine K} [IsOpenImmersion j]
    {ρ : Representation S (GeometricGroup K) V} (A : GenericCurveLocalSystem K j ρ)

local notation "site₀" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "X₀" => (site₀).obj U (BigEtaleSite.contains_ofSet _ (Set.mem_singleton U))
local notation "x₀" => curveGeometricGenericPoint K j
local instance (Z : Scheme.{0}) [h : IrreducibleSpace Z] :
    ConnectedSpace ((BigEtaleSite.ofSet ({Z} : Set Scheme.{0})).obj Z (BigEtaleSite.contains_ofSet _ (Set.mem_singleton Z))).obj :=
  @IrreducibleSpace.connectedSpace Z _ h
local notation "dict" T:arg => finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite (site₀) (X₀) (x₀) T
local notation "mon" B:arg T:arg => (dict T).functor.obj ⟨liftedResidualSystem (B).F,(B).lisse⟩

private def lisseIso : (lisseEtaleSheaf (site₀) (X₀) (x₀) S).obj (mon A S) ≅ liftedResidualSystem A.F :=
  let Φ := dict S
  let Sh := ObjectProperty.ι (fun F : Sheaf U.smallEtaleTopology (ModuleCat.{1} S) ↦ ftlcProperty U S F)
  Sh.mapIso ((Φ.unitIso.app ⟨liftedResidualSystem A.F,A.lisse⟩).symm)

private def restrictFibre {W : ModuleCat.{1} S} (e : V ≃ₗ[S] W) : V ≃ₗ[R] (ModuleCat.restrictScalars (algebraMap R S)).obj W := by
  let := Module.restrictScalars R S W
  let := IsScalarTower.restrictScalars R S W
  exact e.restrictScalars R

/-- Comparison on the original small site, by scalar restriction in the geometric monodromy dictionary. -/
private def restrictSheafIso (B : GenericCurveLocalSystem K j (residualRestrictScalars R ρ)) :
    (restrictCoeff U (algebraMap R S)).obj A.F ≅ B.F := by
  let f := algebraMap R S
  let M := mon A S
  let N := mon B R
  let M' := finiteTypeContinuousModuleRestrictScalars f M
  let a : V ≃ₗ[R] M'.obj.obj.obj.V := restrictFibre R (S := S) (W := M.obj.obj.obj.V) A.linearFibre
  let e : M'.obj.obj.obj.V ≃ₗ[R] N.obj.obj.obj.V := a.symm.trans B.linearFibre
  have eq (g v) : a (ρ g v) = (M'.obj.obj.obj.ρ ((curveGenericMonodromy K j) g)).asHom.hom (a v) :=
    by
      change A.linearFibre (ρ g v) = (M.obj.obj.obj.ρ ((curveGenericMonodromy K j) g)).asHom.hom (A.linearFibre v)
      exact A.linearEquivariant g v
  have comm (g : EtaleFundamentalGroup U (x₀)) (z : M'.obj.obj.obj.V) :
      e ((M'.obj.obj.obj.ρ g).asHom.hom z) = (N.obj.obj.obj.ρ g).asHom.hom (e z) := by
    obtain ⟨g,rfl⟩ := curveGenericMonodromy_surjective K j g
    obtain ⟨v,rfl⟩ := a.surjective z
    change B.linearFibre (a.symm _) = _
    rw [← eq,a.symm_apply_apply]
    change B.linearFibre (ρ g v) = (N.obj.obj.obj.ρ _).asHom.hom (B.linearFibre (a.symm (a v)))
    rw [a.symm_apply_apply]
    exact B.linearEquivariant g v
  let q : M' ≅ N := {
    hom := finiteTypeContinuousModuleLinearHom e.toLinearMap comm
    inv := finiteTypeContinuousModuleLinearHom e.symm.toLinearMap (fun g z ↦ by
      change e.symm ((N.obj.obj.obj.ρ g).asHom.hom z) = (M'.obj.obj.obj.ρ g).asHom.hom (e.symm z)
      apply e.injective
      rw [e.apply_symm_apply,comm,e.apply_symm_apply])
    hom_inv_id := by apply finiteTypeContinuousModule_hom_ext_apply; intro z; exact e.symm_apply_apply z
    inv_hom_id := by apply finiteTypeContinuousModule_hom_ext_apply; intro z; exact e.apply_symm_apply z }
  let res := etaleModuleRestrictScalars f U
  let big := res.mapIso (lisseIso A).symm ≪≫ lisseEtaleSheafRestrictScalarsModuleIso (site₀) (X₀) (x₀) f M ≪≫
    (lisseEtaleSheaf (site₀) (X₀) (x₀) R).mapIso q ≪≫ lisseIso B
  exact (sheafCompose U.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R)).preimageIso big

/-- The compact rank in every degree for an arbitrary small realization of the restricted generic representation. -/
theorem GenericCurveLocalSystem.compactRank_restrictScalars
    (B : GenericCurveLocalSystem K j (residualRestrictScalars R ρ)) (d : ℕ) :
    finrank R ((fourierCompactModuleFunctor j R d).obj B.F) =
      finrank R S * finrank S ((fourierCompactModuleFunctor j S d).obj A.F) :=
  ((fourierCompactModuleFunctor j R d).mapIso (restrictSheafIso R A B).symm).toLinearEquiv.finrank_eq.trans
    (compactFinrank_restrictScalars R j A.F d)

/-- Restriction of scalars preserves the GOS identity, for every realization of the restricted generic action. -/
theorem GenericCurveLocalSystem.eulerPoincare_restrictScalars
    (B : GenericCurveLocalSystem K j (residualRestrictScalars R ρ)) [Fintype (punctures K j)]
    (O : punctures K j → ValuationSubring (GenericPoint K)) (formula : A.eulerPoincare O) : B.eulerPoincare O := by
  have rank := A.compactRank_restrictScalars R B
  have euler : (B.compactEuler : ℝ) = (finrank R S : ℝ) * A.compactEuler := by
    unfold GenericCurveLocalSystem.compactEuler moduleCurveEuler
    rw [rank 0,rank 1,rank 2]
    push_cast
    ring
  unfold GenericCurveLocalSystem.eulerPoincare at formula ⊢
  rw [euler,formula,← Module.finrank_mul_finrank R S V]
  simp only [coefficientSwan_restrictScalars,ENNReal.toReal_mul,ENNReal.toReal_natCast,Nat.cast_mul,← Finset.mul_sum]
  ring

end Scalars

section Character
open KloostermanPolynomialCover
variable {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
local notation "F₀" => RatFunc (Alg k)
local notation "Ω" => GenericPoint (Alg k)

/-- The geometric generic representation is a finite restriction of scalars of a coordinate character
line, allowing irreducible representations of dimension greater than one over the original field. -/
def IsRestrictedCoordinateCharacter {R M : Type} [Field R] [AddCommGroup M] [Module R M]
    (σ : Representation R (GeometricGroup (Alg k)) M) : Prop :=
  kloostermanInfinity (Alg k) ∈ P ∧
    ∃ (S : Type) (field : Field S), letI := field
    ∃ (fin : Finite S) (alg : Algebra R S), letI := fin; letI := alg
    ∃ (H : Type) (fieldH : Field H), letI := fieldH
    ∃ (finH : Fintype H) (algH : Algebra H (Alg k)), letI := finH; letI := algH
      ∃ (ψ : AddChar H S), ψ ≠ 1 ∧ ∃ (v : Ω) (hv : v ^ Fintype.card H - v = algebraMap (F₀) (Ω) RatFunc.X),
        Nonempty (σ.Equiv (residualRestrictScalars R (characterLine (character ψ hv))))

attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {L : E.curveSystem k P} {Q : CurveReduction E L} (D : DescendedCurveCohomology Q)
local notation "κ" => IsLocalRing.ResidueField Q.R
variable {M : Type} [AddCommGroup M] [Module (IsLocalRing.ResidueField Q.R) M]
    (σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) M)

/-- GOS for these possibly nonsplit constituents on their actual punctured curve. -/
theorem DescendedCurveCohomology.eulerPoincare_of_restrictedCoordinate
    (A : GenericCurveLocalSystem (Alg k) D.u σ) (odd : ringChar k ≠ 2)
    (aff : IsRestrictedCoordinateCharacter (P := P) σ) :
    let := Fintype.ofEquiv P D.boundary
    A.eulerPoincare (Q.O ∘ D.boundary.symm) := by
  let := Fintype.ofEquiv P D.boundary
  rcases aff with ⟨pole,S,field,fin,alg,H,fieldH,finH,algH,ψ,nt,v,hv,⟨e⟩⟩
  let := field
  let := fin
  let := alg
  let := fieldH
  let := finH
  let := algH
  have : CharP S 2 := charP_of_injective_algebraMap (algebraMap (κ) S).injective 2
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  have oddH : ringChar H ≠ 2 := by rwa [Algebra.ringChar_eq H (Alg k), ← Algebra.ringChar_eq k (Alg k)]
  let B := puncturedCoordinateCharacterSystem (Alg k) P pole H ψ hv
  apply (A.eulerPoincare_equiv e (A.changeRepresentation e) _).mpr
  apply B.eulerPoincare_restrictScalars (κ)
  apply puncturedCoordinateCharacter_eulerPoincare (Alg k) P pole H ψ hv nt oddH B
  intro x
  simpa only [Function.comp_apply,D.boundary.symm_apply_apply] using D.above x

/-- Once the geometric character is identified, this simple constituent passes the common-cover lower-rank test. -/
theorem CommonConductorCover.lowerRank_of_restrictedCoordinate (C : CommonConductorCover Q)
    [FiniteDimensional (κ) M] (A : GenericCurveLocalSystem (Alg k) D.u σ)
    (h : GenericSubquotient (extendLattice (κ) Q.ρ) σ) (simple : σ.IsIrreducible) (nt : ∃ g, σ g ≠ 1)
    (odd : ringChar k ≠ 2) (aff : IsRestrictedCoordinateCharacter (P := P) σ) : C.lowerRank D A h :=
  (C.finiteConductorWitness_iff_lowerRank D A h).mp (D.finiteConductorWitness_of_eulerPoincare σ A simple nt odd
    (D.eulerPoincare_of_restrictedCoordinate σ A odd aff))

/-- The remaining rank tests after removing the scalar restrictions of nonsplit character lines. -/
def IntegralCurveRemainingRestrictedConductorModels (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (L : E.curveSystem k P),
    ringChar k ≠ 2 → ∃ (Q : CurveReduction E L) (D : DescendedCurveCohomology Q) (C : CommonConductorCover Q),
      ¬IsPGroup 2 (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).asGroupHom.range →
      ∀ {M : Type} [AddCommGroup M] [Module (IsLocalRing.ResidueField Q.R) M]
        [FiniteDimensional (IsLocalRing.ResidueField Q.R) M]
        (σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) M)
        (A : GenericCurveLocalSystem (Alg k) D.u σ) (h : GenericSubquotient (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ) σ),
        σ.IsIrreducible → (∃ g, σ g ≠ 1) → ¬IsCoordinateCharacter (P := P) σ →
        ¬IsGeometricAffineCharacter (P := P) σ → ¬IsRestrictedCoordinateCharacter (P := P) σ → C.lowerRank D A h

theorem lowerConductorModels_of_remainingRestrictedConductorModels
    (models : IntegralCurveRemainingRestrictedConductorModels E) : IntegralCurveLowerConductorModels E := by
  intro k _ _ P L odd
  obtain ⟨Q,D,C,tests⟩ := models k P L odd
  refine ⟨Q,D,C,?_⟩
  intro wild M _ _ _ σ A h simple nt coord aff
  by_cases res : IsRestrictedCoordinateCharacter (P := P) σ
  · exact C.lowerRank_of_restrictedCoordinate D σ A h simple nt odd res
  · exact tests wild σ A h simple nt coord aff res

theorem descentModels_of_remainingRestrictedConductorModels
    (models : IntegralCurveRemainingRestrictedConductorModels E) : IntegralCurveDescentModels E :=
  descentModels_of_lowerConductorModels (lowerConductorModels_of_remainingRestrictedConductorModels models)

end Character
end DimensionGrowth.Fourier
