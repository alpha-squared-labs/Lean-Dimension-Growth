/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierTwoPrimaryMonodromy
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveGenericDescent
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPunctureCoordinates
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveModuleEuler
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSmallCoefficientTower
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.SmallEtaleSitePresentation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GroupCohomology.ModuleUniverseLift

/-! A continuous finite residual lattice unramified on the given open of
the projective line yields a local system in the same small coefficient
universe as compact cohomology. Its representing cover retains the action
of the original coordinate function field. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Module Stacks.ConstantSheaf Stacks.GroupCohomology
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier Stacks.EtaleCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S : Type} [Field S] [Finite S] [CharP S 2] {U : Scheme.{0}} [IrreducibleSpace U]
local notation "site₀" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "baseObj" => (site₀).obj U (BigEtaleSite.contains_ofSet _ (Set.mem_singleton U))
local notation "J" => U.smallEtaleTopology
local notation "dictionary" x:arg => finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite (site₀) (baseObj) x S
local notation "q₂" => ZMod.castHom (by decide : 2 ∣ 2) S

/-- The finite module assigned to a small local system by the module
classification has the underlying geometric fibre of its binary cover. -/
private def dictionaryFibre (F : Sheaf (J) (ModuleCat.{0} S))
    (hF : ftlcProperty U S (liftedResidualSystem F)) (x : GeometricPoint U) :
    ((dictionary x).functor.obj ⟨liftedResidualSystem F,hF⟩).obj.obj.obj.V ≃
      (finiteEtaleFiberFunctor x).obj (residualFibreCover (U := U) F hF) :=
  geometricFibreSetEquiv (site₀) (baseObj) x (zmodFibreSetSheaf 2 (site₀) (baseObj)
    ⟨(restrictScalarsSheafNoncomm.{1} (q₂) (J)).obj (liftedResidualSystem F),
      binaryRestriction_lisse (U := U) F hF⟩)

private theorem dictionaryFibre_equivariant (F : Sheaf (J) (ModuleCat.{0} S))
    (hF : ftlcProperty U S (liftedResidualSystem F)) (x : GeometricPoint U)
    (σ : EtaleFundamentalGroup U x) (v) :
    dictionaryFibre F hF x ((((dictionary x).functor.obj ⟨liftedResidualSystem F,hF⟩).obj.obj.obj.ρ σ).asHom.hom v) =
      σ • dictionaryFibre F hF x v :=
  geometricFibreSetEquiv_smul (site₀) (baseObj) x _ σ v

variable (K : Type) [Field K] (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
  {W : Type} [AddCommGroup W] [Module S W] (ρ : Representation S (GeometricGroup K) W)
local notation "x₀" => curveGeometricGenericPoint K j
local notation "π" => curveGenericMonodromy K j

/-- A small lisse sheaf of modules over the original residue field,
realizing the given generic representation on its geometric fibre. -/
structure GenericCurveLocalSystem where
  F : Sheaf (J) (ModuleCat.{0} S)
  lisse : ftlcProperty U S (liftedResidualSystem F)
  linearFibre : W ≃ₗ[S] ((dictionary (x₀)).functor.obj ⟨liftedResidualSystem F,lisse⟩).obj.obj.obj.V
  linearEquivariant : ∀ g v, linearFibre (ρ g v) =
    ((((dictionary (x₀)).functor.obj ⟨liftedResidualSystem F,lisse⟩).obj.obj.obj.ρ ((π) g)).asHom.hom (linearFibre v))

variable {K j ρ} in
@[no_expose] def GenericCurveLocalSystem.fibre (A : GenericCurveLocalSystem K j ρ) :
    W ≃ (finiteEtaleFiberFunctor (x₀)).obj (residualFibreCover (U := U) A.F A.lisse) :=
  A.linearFibre.toEquiv.trans (dictionaryFibre A.F A.lisse (x₀))

variable {K j ρ} in
theorem GenericCurveLocalSystem.equivariant (A : GenericCurveLocalSystem K j ρ) (g v) :
    A.fibre (ρ g v) = (π) g • A.fibre v := by
  change dictionaryFibre A.F A.lisse (x₀) (A.linearFibre (ρ g v)) = _
  rw [A.linearEquivariant, dictionaryFibre_equivariant]
  rfl

/-- The geometric generic group realizes precisely the continuous finite
representations trivial on its kernel, as small lisse module sheaves on
the original open. This keeps the residual coefficient field and all
vectors of the representation. -/
theorem genericCurveLocalSystem_iff [Finite W] :
    Nonempty (GenericCurveLocalSystem K j ρ) ↔
      (π).toMonoidHom.ker ≤ ρ.ker ∧ ∀ v, IsOpen {g | ρ g v = v} := by
  constructor
  · rintro ⟨A⟩
    exact (curveGenericCover_iff K j ρ).mp ⟨_,A.fibre,A.equivariant⟩
  rintro ⟨ker,op⟩
  obtain ⟨τ,factor⟩ := curveGenericRepresentation_descends K j ρ ker
  have fac (g) : τ ((π) g) = ρ g := DFunLike.congr_fun factor g
  have continuous (v : W) : IsOpen {σ | τ σ v = v} := by
    apply (curveGenericMonodromy_isQuotientMap K j).isOpen_preimage.mp
    change IsOpen {g | τ ((π) g) v = v}
    simpa only [fac] using op v
  let M := ofRepresentation τ ((isContinuous_actionOfRepresentation_iff τ).mpr continuous)
  let V : FiniteTypeContinuousModule.{0,1,1} S (EtaleFundamentalGroup U (x₀)) :=
    ⟨uliftContinuousModule.{0,1,0,1} M, show Module.Finite S (ULift.{1} W) from Module.Finite.of_finite⟩
  let D := dictionary (x₀)
  let A := D.inverse.obj V
  have underlying : IsFiniteLocallyConstant (J) ((sheafCompose (J) (forget (ModuleCat.{1} S))).obj A.obj) := by
    apply isFiniteLocallyConstant_forgetModule (J) S A.obj
    refine ⟨fun T ↦ ?_⟩
    obtain ⟨I,T',f,cov,h⟩ := A.property T
    refine ⟨I,T',f,cov,fun i ↦ ?_⟩
    obtain ⟨N,fg,triv⟩ := h i
    exact ⟨N,(moduleCat_isFG_iff_finite S N).mp fg,triv⟩
  obtain ⟨F,⟨u⟩⟩ := Deligne.moduleLift_essImage_of_small U S A.obj
    (Deligne.finiteLocallyConstantModule_smallSections U S A.obj underlying)
  have hF : ftlcProperty U S (liftedResidualSystem F) :=
    isFiniteTypeLocallyConstant_congr (J) S u.symm A.property
  let B := D.functor.obj ⟨liftedResidualSystem F,hF⟩
  let i : V ≅ B := (D.counitIso.app V).symm ≪≫ D.functor.mapIso (ObjectProperty.isoMk _ u.symm)
  let underlyingModule := finiteTypeContinuousModuleι S (EtaleFundamentalGroup U (x₀)) ⋙
    continuousModuleToModuleCat S (EtaleFundamentalGroup U (x₀))
  let e : ULift.{1} W ≃ₗ[S] B.obj.obj.obj.V := (underlyingModule.mapIso i).toLinearEquiv
  refine ⟨⟨F,hF,ULift.moduleEquiv.symm.trans e,?_⟩⟩
  intro g v
  have comp := ConcreteCategory.congr_hom (i.hom.hom.hom.hom.comm ((π) g)) (ULift.up v)
  change e (ULift.up (τ ((π) g) v)) = (B.obj.obj.obj.ρ ((π) g)).asHom.hom (e (ULift.up v)) at comp
  exact fac g ▸ comp

omit [CharP S 2] in
variable {K j ρ} in
/-- Two small residual sheaves realizing the same linear generic action
are isomorphic on the original open. The generic action already tests
equivariance for every element of its geometric fundamental group. -/
theorem GenericCurveLocalSystem.nonempty_iso (A B : GenericCurveLocalSystem K j ρ) :
    Nonempty (A.F ≅ B.F) := by
  let D := dictionary (x₀)
  let M := D.functor.obj ⟨liftedResidualSystem A.F,A.lisse⟩
  let N := D.functor.obj ⟨liftedResidualSystem B.F,B.lisse⟩
  let e := A.linearFibre.symm.trans B.linearFibre
  have comm (σ : EtaleFundamentalGroup U (x₀)) (a : M.obj.obj.obj.V) :
      e ((M.obj.obj.obj.ρ σ).asHom.hom a) = (N.obj.obj.obj.ρ σ).asHom.hom (e a) := by
    obtain ⟨g,rfl⟩ := curveGenericMonodromy_surjective K j σ
    obtain ⟨v,rfl⟩ := A.linearFibre.surjective a
    change B.linearFibre (A.linearFibre.symm _) =
      (N.obj.obj.obj.ρ ((π) g)).asHom.hom (B.linearFibre (A.linearFibre.symm (A.linearFibre v)))
    rw [← A.linearEquivariant, A.linearFibre.symm_apply_apply, A.linearFibre.symm_apply_apply, B.linearEquivariant]
  let f : M ⟶ N := ObjectProperty.homMk ((homEquiv S _ M.obj N.obj).symm ⟨e.toLinearMap,comm⟩)
  have hi : IsIso f.hom.hom.hom.hom := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have h₁ : IsIso f.hom.hom.hom := Action.isIso_of_hom_isIso _
  have h₂ : IsIso f.hom.hom := by
    have : IsIso ((ObjectProperty.ι _).map f.hom.hom) := h₁
    exact (ObjectProperty.fullyFaithfulι _).isIso_of_isIso_map f.hom.hom
  have h₃ : IsIso f.hom := by
    have : IsIso ((ObjectProperty.ι _).map f.hom) := h₂
    exact (ObjectProperty.fullyFaithfulι _).isIso_of_isIso_map f.hom
  have : IsIso ((ObjectProperty.ι _).map f) := h₃
  have : IsIso f := (ObjectProperty.fullyFaithfulι _).isIso_of_isIso_map f
  let i := D.functor.preimageIso (asIso f)
  exact ⟨(sheafCompose (J) (ModuleCat.uliftFunctor.{1,0} S)).preimageIso ((ObjectProperty.ι _).mapIso i)⟩

variable {K j ρ} in
/-- The Euler characteristic of the descended sheaf, computed directly
by compact cohomology on its original open of the projective line. -/
def GenericCurveLocalSystem.compactEuler (A : GenericCurveLocalSystem K j ρ) : ℤ :=
  moduleCurveEuler j A.F

omit [CharP S 2] in
variable {K j ρ} in
theorem GenericCurveLocalSystem.compactEuler_eq (A B : GenericCurveLocalSystem K j ρ) :
    A.compactEuler = B.compactEuler := by
  obtain ⟨e⟩ := A.nonempty_iso B
  have h (i) := ((fourierCompactModuleFunctor j S i).mapIso e).toLinearEquiv.finrank_eq
  simp only [GenericCurveLocalSystem.compactEuler,moduleCurveEuler,h]

variable {K j ρ} in
/-- Finite-coefficient Grothendieck–Ogg–Shafarevich on the given open.
The valuations index its punctures and the conductor uses the generic
action realized by this sheaf. -/
def GenericCurveLocalSystem.eulerPoincare (A : GenericCurveLocalSystem K j ρ)
    (O : punctures K j → ValuationSubring (GenericPoint K)) [Fintype (punctures K j)] : Prop :=
  (A.compactEuler : ℝ) = (finrank S W : ℝ) * (2 - Nat.card (punctures K j)) -
    ∑ x, (coefficientSwan (O x) ρ).toReal

section Curve
open ArtinSchreierInfinity CategoryTheory.Limits
open scoped TensorProduct
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {L : E.curveSystem k P} (Q : CurveReduction E L)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "τ" => extendLattice (κ) Q.ρ

/-- The small residual sheaf of an integral curve lattice on the
specified unramified open. Its isomorphism class is determined by the
generic representation. -/
def CurveReduction.descendedSystem {V : Scheme.{0}} (u : V ⟶ binaryProjectiveLine (Alg k))
    [IsOpenImmersion u] [IrreducibleSpace V]
    (unramified : (curveGenericMonodromy (Alg k) u).toMonoidHom.ker ≤ (τ).ker)
    (continuous : ∀ v, IsOpen {g | (τ) g v = v}) : GenericCurveLocalSystem (Alg k) u (τ) := by
  have : Finite ((κ) ⊗[Q.R] Q.V) := Module.finite_of_finite (κ)
  exact Classical.choice ((genericCurveLocalSystem_iff (Alg k) u (τ)).mpr ⟨unramified,continuous⟩)

local notation "openCurve" => coordinatePuncturedLine (Alg k) P
local notation "inclusion" => (openCurve).ι

/-- Comparisons for the actual curve specified by the input coordinates.
The lattice descends on this open and each valuation extends the
normalized place of its own puncture. -/
structure DescendedCurveCohomology where
  above : ∀ x : P, (Q.O x).comap (algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k))) =
    (FixedSquareEllipticOpen.parameterPlace x.val).valuationSubring
  unramified : (curveGenericMonodromy (Alg k) (inclusion)).toMonoidHom.ker ≤ (τ).ker
  continuous : ∀ v, IsOpen {g | (τ) g v = v}
  compact : ∀ d : Fin 3, Nonempty (((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology (d.val : ℤ)) ≃ₗ[κ]
    (fourierCompactModuleFunctor (inclusion) (κ) d.val).obj (Q.descendedSystem (inclusion) unramified continuous).F)
  off : ∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology i)

variable {Q} in
abbrev DescendedCurveCohomology.u (_D : DescendedCurveCohomology Q) := (inclusion)

variable {Q} in
abbrev DescendedCurveCohomology.boundary (_D : DescendedCurveCohomology Q) := coordinatePunctureEquiv (Alg k) P

variable {Q} in
/-- At each specified coordinate puncture the absolute residual
conductor is finite, for the chosen prolongation of that discrete place. -/
theorem DescendedCurveCohomology.residueSwan_lt_top (D : DescendedCurveCohomology Q) (x : P) : Q.residueSwan x < ⊤ := by
  have : Finite ((κ) ⊗[Q.R] Q.V) := Module.finite_of_finite (κ)
  exact coefficientSwan_lt_top_of_openStabilizers (τ) D.continuous
    (FixedSquareEllipticOpen.parameterPlace x.val) (FixedSquareEllipticOpen.parameterPlace_surjective x.val) (Q.O x) (D.above x)

variable {Q} in
def DescendedCurveCohomology.realization (D : DescendedCurveCohomology Q) : ResidualCurveRealization Q := by
  let F := Q.descendedSystem D.u D.unramified D.continuous
  exact ⟨(openCurve).toScheme,D.u,D.boundary,F.F,F.lisse,F.fibre,F.equivariant,D.compact,D.off⟩

variable {Q} (D : DescendedCurveCohomology Q) in
theorem DescendedCurveCohomology.compactEuler :
    (specializeComplex (IsLocalRing.residue Q.R) Q.C).homologyEulerChar =
      (Q.descendedSystem D.u D.unramified D.continuous).compactEuler :=
  Q.residualCompactEuler (fun i ↦ finrank (κ) ((fourierCompactModuleFunctor D.u (κ) i).obj
    (Q.descendedSystem D.u D.unramified D.continuous).F)) (fun d ↦ (D.compact d).some.finrank_eq) D.off

variable {Q} (D : DescendedCurveCohomology Q) in
/-- The finite-coefficient formula on the descended sheaf is exactly
the identity needed for the integral lattice and the shared realization. -/
theorem DescendedCurveCohomology.residueFormula_iff :
    letI := Fintype.ofEquiv P D.boundary
    Q.ResidueFormula ↔ (Q.descendedSystem D.u D.unramified D.continuous).eulerPoincare (Q.O ∘ D.boundary.symm) := by
  let := Fintype.ofEquiv P D.boundary
  unfold CurveReduction.ResidueFormula GenericCurveLocalSystem.eulerPoincare
  rw [D.compactEuler,← Nat.card_congr D.boundary,Nat.card_eq_fintype_card,Fintype.card_coe]
  have sums := Fintype.sum_equiv D.boundary (fun x ↦ (Q.residueSwan x).toReal)
    (fun y ↦ (coefficientSwan (Q.O (D.boundary.symm y)) (τ)).toReal)
    (fun x ↦ by rw [D.boundary.symm_apply_apply]; rfl)
  rw [sums]
  rfl

variable {Q} (D : DescendedCurveCohomology Q) in
theorem DescendedCurveCohomology.eulerPoincare_of_twoPrimary [NeZero (2 : Alg k)]
    (image : IsPGroup 2 (τ).asGroupHom.range) :
    letI := Fintype.ofEquiv P D.boundary
    (Q.descendedSystem D.u D.unramified D.continuous).eulerPoincare (Q.O ∘ D.boundary.symm) :=
  D.residueFormula_iff.mp (Q.residueFormula_iff_curveFormula.mpr
    (D.realization.curveFormula_of_twoPrimary (D.realization.twoPrimary_iff.mpr image)).1)

/-- The remaining integral comparisons on the given étale realization.
The residual module local system is supplied by descent on each open. -/
def IntegralCurveDescentModels (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (L : E.curveSystem k P),
    ringChar k ≠ 2 → ∃ (Q : CurveReduction E L) (D : DescendedCurveCohomology Q),
      letI := Fintype.ofEquiv P D.boundary
      ¬IsPGroup 2 (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).asGroupHom.range →
        (Q.descendedSystem D.u D.unramified D.continuous).eulerPoincare (Q.O ∘ D.boundary.symm)

theorem monodromyModels_of_descentModels (models : IntegralCurveDescentModels E) : IntegralCurveMonodromyModels E := by
  intro k _ _ P L odd
  obtain ⟨Q,D,other⟩ := models k P L odd
  exact ⟨Q,⟨D.realization⟩,fun h ↦ D.residueFormula_iff.mpr (other h)⟩
end Curve
end DimensionGrowth.Fourier
