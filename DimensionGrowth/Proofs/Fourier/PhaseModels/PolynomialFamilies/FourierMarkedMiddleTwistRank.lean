/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedTwistRank
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierMiddlePolynomialRank
import all DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierMiddlePolynomialRank
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericCharacterLine
import all DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedCharacterEuler
import all DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierLinearGenericStalk
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzTwistedLisseCoefficients
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityEtaleLineProjection
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleTensorPointAction
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSmallLisseLevels

/-! The finite-coefficient middle extension in the bounded-phase scalar dilation argument on its
original affine line. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Module Polynomial
open scoped Classical TensorProduct
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleBaseChange
open EllipticArtinSchreier ArtinSchreierInfinity ArtinSchreierTwist FixedSquareEllipticOpen KloostermanPolynomialCover
attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

section Tensor
variable {K S V : Type} [Field K] [Field S] [Finite S] [CharP S 2] [AddCommGroup V] [Module S V]
  {U : Scheme.{0}} [IrreducibleSpace U] {j : U ⟶ binaryProjectiveLine K} [IsOpenImmersion j]
  {ρ : Representation S (GeometricGroup K) V} (F : GenericCurveLocalSystem K j ρ)
  {χ : GeometricGroup K →* Sˣ} (L : GenericCurveLocalSystem K j (characterLine χ))
local notation "η" => curveGeometricGenericPoint K j
local notation "Φ" => Scheme.pointSmallEtale (η).hom
local notation "Ω" => AlgebraicClosure (RatFunc K)
local notation "src" g:arg => Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (AlgEquiv.toRingEquiv g)).op
local notation "act" g:arg => smallEtalePointHom U
  (⟨(src g).hom,sourceAut_fixesCurveGenericPoint K j g⟩ : GeometricPoint.Hom (η) (η))

private def lineTwist (ρ : Representation S (GeometricGroup K) V) (χ : GeometricGroup K →* Sˣ) :
    Representation S (GeometricGroup K) V where
  toFun g := (χ g : S) • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext v
    simp only [map_mul,Units.val_mul,mul_apply_eq_comp,LinearMap.smul_apply,map_smul,smul_smul,mul_comm]

/-- Tensor the original two sheaves, retaining their common geometric generic point. -/
private def tensorCharacterSystem :
    {A : GenericCurveLocalSystem K j (lineTwist ρ χ) // A.F = F.F ⊗ L.F} := by
  let eF := F.linearFibre.trans (dictionaryStalkLinearEquiv F.F F.lisse (η))
  let eL := L.linearFibre.trans (dictionaryStalkLinearEquiv L.F L.lisse (η))
  let fibre := (Functor.Monoidal.μIso (Φ).sheafFiber F.F L.F).toLinearEquiv
  let basis := (TensorProduct.rid S V).symm.trans ((TensorProduct.congr eF eL).trans fibre)
  have fg {W : Type} [AddCommGroup W] [Module S W] {σ : Representation S (GeometricGroup K) W}
      (A : GenericCurveLocalSystem K j σ) :=
    Deligne.smallModule_finiteLisse_of_lift U S A.F _ (Iso.refl _) A.lisse
  have l := Deligne.liftedModule_finiteTypeLocallyConstant U S (F.F ⊗ L.F)
    (Katz.tensorFiniteLisse F.F L.F (fg F) (fg L))
  have action (g : Gal((Ω)/(RatFunc K))) (v : V) :
      basis (lineTwist ρ χ (g.restrictNormal (GenericPoint K)) v) =
        (act g).sheafFiber.app (F.F ⊗ L.F) (basis v) := by
    let t := g.restrictNormal (GenericPoint K)
    have hf : eF (ρ t v) = (act g).sheafFiber.app F.F (eF v) := by
      change dictionaryStalkEquiv _ _ _ (F.linearFibre (ρ t v)) = _
      rw [F.linearEquivariant]
      exact dictionaryStalkEquiv_galois K j F.F F.lisse g _
    have hl : eL ((χ t : S) • (1:S)) = (act g).sheafFiber.app L.F (eL 1) := by
      change dictionaryStalkEquiv _ _ _ (L.linearFibre (characterLine χ t 1)) = _
      rw [L.linearEquivariant]
      exact dictionaryStalkEquiv_galois K j L.F L.lisse g _
    have eval (w : V) : fibre.symm (basis w) = eF w ⊗ₜ[S] eL 1 := by
      change fibre.symm (fibre _) = _
      rw [fibre.symm_apply_apply]
      rfl
    apply fibre.symm.injective
    have nat := ConcreteCategory.congr_hom (EtaleLinearHom.sheafTensor_pointMap (act g) F.F L.F) (basis v)
    change fibre.symm ((act g).sheafFiber.app (F.F ⊗ L.F) (basis v)) =
      ((act g).sheafFiber.app F.F ⊗ₘ (act g).sheafFiber.app L.F) (fibre.symm (basis v)) at nat
    rw [nat,eval,eval]
    change eF ((χ t : S) • ρ t v) ⊗ₜ[S] eL 1 =
      ((act g).sheafFiber.app F.F (eF v)) ⊗ₜ[S] ((act g).sheafFiber.app L.F (eL 1))
    rw [← hf,← hl,map_smul,map_smul,TensorProduct.smul_tmul,TensorProduct.tmul_smul]
  exact ⟨genericCurveSystemOfStalk K j (F.F ⊗ L.F) l _ basis action,rfl⟩
end Tensor

variable {k S V : Type} [Field k] [Fintype k] [Field S] [Finite S] [CharP S 2]
  [AddCommGroup V] [Module S V] [FiniteDimensional S V]
  {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
local notation "K" => Alg k
variable (P : Finset (Point (Alg k) 2)) (inf : kloostermanInfinity (Alg k) ∈ P)
local notation "j" => (coordinatePuncturedLine (K) P).ι

/-- Inclusion of the original marked open into the standard polynomial affine line. -/
abbrev markedPolynomialLineInclusion :=
  puncturedCharacterInclusion (K) P inf ≫ parameterInclusion (1 : Polynomial (K))
local notation "u" => markedPolynomialLineInclusion P inf
omit [Fintype k] in
private theorem markedPolynomialLineInclusion_comp : (u) ≫ parameterLineChart (K) = (j) := by
  rw [markedPolynomialLineInclusion,Category.assoc]
  exact inclusion_fac _ _ _

variable (O : P → ValuationSubring (GenericPoint (Alg k)))
  (above : ∀ x : P, (O x).comap (algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k))) =
    (parameterPlace x.val).valuationSubring)
  (ρ : Representation S (GeometricGroup (Alg k)) V)
  (F : GenericCurveLocalSystem (Alg k) (coordinatePuncturedLine (Alg k) P).ι ρ)
  (tame : ∀ t : ℝ, 0 < t → upperAt (RatFunc (Alg k)) (O ⟨_,inf⟩) t ≤ ρ.ker)
  (ψ : AddChar k S) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
local notation "line" f:arg => characterSheaf f (finiteEtale_fibre k (Polynomial (K)) f).1 ψ


private def markedPolynomialCharacter (f : Polynomial (K)) {z : GenericPoint (K)}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc (K)) (GenericPoint (K)) (value f)) :
    {A : GenericCurveLocalSystem (K) (j) (characterLine (character ψ root)) //
      A.F = (arithmeticPullback (u) (ModuleCat.{0} S)).obj (line f)} := by
  apply genericCharacterLine (j) ψ root f _ (algebraMap (Polynomial (K)) (RatFunc (K)))
  · intro a
    exact (IsScalarTower.algebraMap_apply k (Polynomial (K)) (RatFunc (K)) a).symm
  · apply (cancel_mono (parameterLineChart (K))).mp
    rw [Category.assoc,markedPolynomialLineInclusion_comp]
    change (Spec.map _ ≫ puncturedLineGenericPoint (K) (j)) ≫ (j) = _
    rw [Category.assoc,puncturedLineGenericPoint_comp,← Category.assoc,← Spec.map_comp]
    rfl
  · rfl

include p above tame nt odd F in
/-- All nonzero geometric frequencies have the same first compact rank on
the full affine line for the actual ordinary middle extension of the tensor.
The fixed boundary contribution comes from the untwisted finite punctures. -/
theorem markedLinearTwist_constantMiddleRank :
    ∃ h : ℝ, ∀ a : (K), a ≠ 0 → (polynomialMiddleRank (u) (F.F ⊗ (arithmeticPullback (u) (ModuleCat.{0} S)).obj (line (Polynomial.C a * Polynomial.X))) : ℝ) = h := by
  let j' := (u) ≫ parameterLineChart (K)
  have eq : j' = (j) := markedPolynomialLineInclusion_comp P inf
  let := Fintype.ofEquiv P (coordinatePunctureEquiv (K) P)
  let : Fintype (punctures (K) j') := eq.symm ▸ inferInstanceAs (Fintype (punctures (K) (j)))
  obtain ⟨h,ranks⟩ := markedLinearTwist_constantFirstRank (p := p) P inf O above ρ tame ψ nt odd
  refine ⟨h - polynomialBoundaryRank (u) F.F,?_⟩
  intro a ha
  let f := Polynomial.C a * Polynomial.X
  obtain ⟨z,root⟩ := ArtinSchreierTwist.exists_root k (GenericPoint (K))
    (algebraMap (RatFunc (K)) (GenericPoint (K)) (value f))
  let L := markedPolynomialCharacter P inf ψ f root
  let A := tensorCharacterSystem F L.val
  have tensor : A.val.F = F.F ⊗ (arithmeticPullback (u) (ModuleCat.{0} S)).obj (line f) := (A.property).trans (congrArg (fun G ↦ F.F ⊗ G) L.property)
  have corr := A.val.firstRank_lineCorrection (u) eq F.F (line f) (characterSheaf_isLocallyLine f _ ψ) (eqToIso tensor)
  have openRank := ranks a ha root A.val (fun _ _ ↦ rfl)
  rw [corr] at openRank
  push_cast at openRank
  rw [← tensor]
  linarith

include p above tame nt odd F in
/-- The first compact rank of the middle extension tensored on the affine
line with the genuine Artin–Schreier sheaf in every nonzero frequency. -/
theorem markedMiddleExtension_linearTwist_firstRank :
    ∃ h : ℝ, ∀ a : (K), a ≠ 0 →
      (finrank S ((fourierCompactModuleFunctor (parameterLineChart (K)) S 1).obj
        (((push (u) S).obj F.F) ⊗ (line (Polynomial.C a * Polynomial.X)))) : ℝ) = h := by
  obtain ⟨h,rank⟩ := markedLinearTwist_constantMiddleRank (p := p) P inf O above ρ F tame ψ nt odd
  refine ⟨h,fun a ha ↦ ?_⟩
  let f := Polynomial.C a * Polynomial.X
  let L := line f
  let H := arithmeticPullback (u) (ModuleCat.{0} S)
  let d := push (u) S
  let e : d.obj F.F ⊗ L ≅ d.obj (F.F ⊗ H.obj L) :=
    (β_ _ _) ≪≫ (EndpointOrthogonality.etaleLinePushIso (u) L (characterSheaf_isLocallyLine f _ ψ)).app F.F ≪≫ d.mapIso (β_ _ _)
  let cmp := (fourierCompactModuleFunctor (parameterLineChart (K)) S 1).mapIso e
  exact (congrArg (fun t : ℕ ↦ (t : ℝ)) cmp.toLinearEquiv.finrank_eq).trans (rank a ha)

end DimensionGrowth.Fourier
