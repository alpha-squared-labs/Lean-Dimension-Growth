/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSchemeKernelTranslations
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioLisseCharacterTensor
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioOrderCurveCoinvariants
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffinePhaseTwist
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafPullback

/-! The negative phase on the actual ratio curve kills the compact top
of the pullback of any lisse finite torus module at each original precision. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Polynomial CommAlgCat
  Stacks.ConstantSheaf Stacks.ArtinSchreier Stacks.EtaleCohomology Stacks.GroupCohomology
namespace DimensionGrowth.RatioLeray
open DimensionGrowth.Fourier ArtinSchreierTwist EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local instance (A : Type) [Ring A] (Y : Scheme.{0}) :
    EnoughInjectives (EtaleModules.{0,0} A Y) := etaleModules_enoughInjectives.{0,0} A Y

private def lisseRepresentedIso (B : BigEtaleSite.{0}) (X : B.Scheme) [ConnectedSpace X.obj]
    (x : GeometricPoint X.obj) {A : Type} [CommRing A] [Finite A]
    (P : FiniteTypeContinuousModule.{0,1,1} A (EtaleFundamentalGroup X.obj x)) :
    (lisseEtaleSheaf B X x A).obj P ≅ (representationSheaf B X x A).obj P := by
  let F := (lisseEtaleSheaf B X x A).obj P
  let L := sheafCompose X.obj.smallEtaleTopology (ModuleCat.uliftFunctor.{0,1} A)
  let undo : L.obj F ≅ F := ObjectProperty.isoMk _
    (NatIso.ofComponents (fun V ↦ (ULift.moduleEquiv.{0} (R:=A) (M:=F.obj.obj V)).toModuleIso) (fun _ ↦ rfl))
  exact undo.symm ≪≫ ((representationSheafIsoEtaleSite B X x A).app P).symm

variable {k K : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] [Algebra k (LaurentPolynomial K)]
    (U κ : K) (c : Bool) [IsDomain (ratioTorusSource U c)]
local notation "R" => LaurentPolynomial K
local notation "S" => ratioTorusSource U c
local notation "Y" => Spec (.of (S))
local notation "T₀" => Spec (.of (R))
local notation "Ω" => AlgebraicClosure (FractionRing (S))
local notation "base" => Spec.algebraMap (R) (S)
local notation "y" => ratioAffineSchemePoint (S) (Ω)
local notation "ρ₀" => AdjoinRoot.root (Polynomial.X ^ 2 - (Polynomial.X - Polynomial.C (ratioTorusCoefficient U c)))
local notation "w" => algebraMap (R) (S) (LaurentPolynomial.C (-κ)) * (ρ₀)
local notation "oy" => ratioSchemePhaseLift (Ω) (w) (affinePhaseLift k (Ω) (w))
local instance : ConnectedSpace (Y) :=
  let _ : IrreducibleSpace (PrimeSpectrum (S)) := PrimeSpectrum.irreducibleSpace
  IrreducibleSpace.connectedSpace (PrimeSpectrum (S))
variable (B : BigEtaleSite.{0}) (hy : B.Contains (Spec (.of (ratioTorusSource U c))))
    (hr : B.Contains (Spec (.of (LaurentPolynomial K))))
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "Y₁" => B.obj (Y) hy
local notation "T₁" => B.obj (T₀) hr
local instance : ConnectedSpace (Y₁).obj := inferInstanceAs (ConnectedSpace (Y))
local instance : ConnectedSpace (T₁).obj := IrreducibleSpace.connectedSpace (PrimeSpectrum (R))
variable (u : U ≠ 0) (odd : (2:K) ≠ 0) (nz : κ ≠ 0) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "D" => RatioChart.compactification U u c
local notation "Λ" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "ξ" n:arg => originalOrderCharacter ι ψ n
local notation "Phase" n:arg => affineFourierPhase k (Λ n) (ξ n) B o (w)
local notation "I" n:arg => etaleModuleInverseImage.{0,0} (Λ n) (base)

include p odd nz hr hy in
/-- For either ratio map, any finite locally constant module on the whole
torus, with its own possibly nonfree stalk at this precision, gives zero
compact H² after pullback and tensor with the phase −κρ. -/
theorem ratioTorus_lisseTwistedRowCompactTwo (hk : ringChar k ≠ 2) (nt : ψ ≠ 1) (n : ℕ)
    (F : EtaleModules.{0,0} (Λ n) (T₀)) (loc : IsFiniteTypeLocallyConstant (Λ n) (T₀).smallEtaleTopology F) :
    Subsingleton ((((etaleModuleGlobalSections.{0,0} (Λ n) (D).Xbar).rightDerivedPlus (2:ℤ)).obj
      ((etaleModuleExtensionByZero.{0,0} (Λ n) (D).j).obj ((I n).obj F ⊗ Phase n)))) := by
  let A := Λ n
  let x := (y).map (base)
  let Q := finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite B (T₁) x A
  let P := Q.functor.obj ⟨F,loc⟩
  let f : (Y₁) ⟶ (T₁) := ObjectProperty.homMk (base)
  let π := etaleFundamentalGroupMap (base) (y)
  let P₁ := (finiteTypeContinuousModuleRes A π).obj P
  let θ := artinSchreierCharacter k (S) (w) (ξ n) (y) (oy)
  let ht := isOpen_ker_artinSchreierCharacter k (S) (w) A (ξ n) (y) (oy)
  let N := ratioCharacterTwistModule P₁ θ ht
  let C := characterContinuousModule A θ ht
  let L := lisseEtaleSheaf B (Y₁) (y) A
  have e : F ≅ (lisseEtaleSheaf B (T₁) x A).obj P := (ObjectProperty.ι _).mapIso (Q.unitIso.app ⟨F,loc⟩)
  have pull : (I n).obj F ≅ L.obj P₁ :=
    (I n).mapIso e ≪≫ (nonempty_etaleModuleInverseImage_lisseEtaleSheaf_iso B f (y) A P).some
  let a := Polynomial.aeval («R»:=k) (w)
  have eq : a Polynomial.X = (w) := Polynomial.aeval_X _
  have ph : Phase n ≅ L.obj C := by
    let point (s : S) := ratioSchemePhaseLift (Ω) s (affinePhaseLift k (Ω) s)
    let phaseAt (s : S) := artinSchreierLevelSheaf k (S) s A (ξ n) B hy (y) (point s)
    let h := nonempty_etaleModuleInverseImage_artinSchreierLevelSheaf_iso_of_basePoint (Polynomial k)
      A (ξ n) B (schemeSizeBelow_spec_polynomial k B) a hy o (y)
      (point (a Polynomial.X))
    exact h.some ≪≫ eqToIso (congrArg phaseAt eq)
  let compare := (pull ⊗ᵢ ph) ≪≫ ratioLisseCharacterTensorIso B (Y₁) (y) P₁ θ ht ≪≫ lisseRepresentedIso B (Y₁) (y) N
  have := RatioChart.compactification_integral U u c
  have := RatioChart.compactification_smooth U u c
  have van := ratioTorus_orderCompactTwo B ι ψ (Y₁) (y) (D).p (RatioChart.compactification_dimension U u c)
    (D).j (RatioChart.compactification_finiteBoundary U u c) hk odd nt n N (by
      intro a
      obtain ⟨g,hg,phase⟩ := ratioScheme_kernelPhaseScalars (p:=p) U κ c u odd nz (ξ n) a
      refine ⟨g,fun v ↦ ?_⟩
      change (θ g : A) • ((P.obj.obj.obj.ρ (π g)).asHom.hom v) = (ξ n) a • v
      change π g = 1 at hg
      change (θ g : A) = (ξ n) a at phase
      rw [hg,phase,map_one]
      rfl)
  exact (((etaleModuleGlobalSections.{0,0} A (D).Xbar).rightDerivedPlus (2:ℤ)).mapIso
    ((etaleModuleExtensionByZero.{0,0} A (D).j).mapIso compare)).toLinearEquiv.injective.subsingleton
end DimensionGrowth.RatioLeray
