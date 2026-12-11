/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSmoothLeadingFiniteRows
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSmoothLeadingParameter
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffinePhaseTwist

/-! Pull the lisse finite-order universal row onto the actual affine
polynomial family, with the chosen compactification on each side. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
  Stacks.EtaleCohomology Stacks.ConstantSheaf Stacks.ArtinSchreier Stacks.Frobenius
namespace DimensionGrowth.WeilDeformation
open DimensionGrowth.PhasePair DimensionGrowth.Fourier BettiPhaseGraph EllipticArtinSchreier
  ArtinSchreierTwist.SchemeMonodromy ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard hasSheafify_etaleModules_fourierKernel
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
variable (k : Type) [Field k] [Fintype k] (m d : ℕ) {A : Type} [CommRing A] [Algebra k A]
  (F : Poly A (m+1)) (degree : F.totalDegree ≤ d+1)
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (n : ℕ)
  (B : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "Λ" => characterOrderLevel ι ψ (n+1)
local notation "χ" => originalOrderCharacter ι ψ n
local notation "C₀" => CoeffRing k (m+1) (d+1)
local notation "T₀" => Poly (C₀) (m+1)
local notation "T" => Poly A (m+1)
local notation "P₀" => universalPhase k (m+1) (d+1)
local notation "f" => Spec.algebraMap A (T)
local notation "p" => Spec.algebraMap (C₀) (T₀)
local notation "a₀" => familyCoefficients k (d+1) F
local notation "α" => mapAlgHom (σ:=Fin (m+1)) (a₀)
local notation "sp" t:arg => Spec.map (CommRingCat.ofHom t)
local notation "a" => sp (a₀).toRingHom
local notation "b" => sp (α).toRingHom
local notation "O" => parameterOpen k m d
local notation "phase" r:arg => affineFourierPhase k (Λ) (χ) B o r
variable (j : CompactificationOf (Over.mk (Spec.algebraMap A (Poly A (m+1)))))
local instance : LocallyOfFiniteType (f) :=
  (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
local instance : LocallyOfFiniteType (p) :=
  (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
local instance : ConnectedSpace (Spec (.of (T₀))) := IrreducibleSpace.connectedSpace (PrimeSpectrum (T₀))

/-- The parameter morphism of a family whose leading form is smooth. -/
@[expose] def affineSmoothParameter (good : Set.range (a).base ⊆ (O).carrier) :
    Spec (.of A) ⟶ (O).toScheme :=
  IsOpenImmersion.lift (O).ι (a) (by rw [Scheme.Opens.range_ι]; exact good)

local notation "x₀" => geometricPointAt (Spec (.of (T₀))) (Classical.arbitrary _)
local notation "J₀" => affineCompactification (C₀) (m+1)

/-- Compact base change from the same universal smooth-leading family for
every affine parameter algebra and every choice of compactification. -/
def affineSmoothOrderRowIso (good : Set.range (a).base ⊆ (O).carrier) (q : ℕ) :
    (etaleModuleInverseImage.{0,0} (Λ) (affineSmoothParameter k m d F good)).obj
      (openCompactImage k m d (Λ) (χ) B (x₀) (J₀) q) ≅
      relativeCompactCohomology (Λ) (f) j (phase F) q := by
  let opn := affineSmoothParameter k m d F good
  have comp : opn ≫ (O).ι = (a) := IsOpenImmersion.lift_fac ..
  let x := geometricPointAt (Spec (.of (T₀))) (Classical.arbitrary _)
  let h₀ := familyTotal_size k (m+1) (d+1) B
  let L := phaseLevelSheaf (Λ) (χ) B h₀ x (P₀)
  let J := affineCompactification (C₀) (m+1)
  let H := familyCompactImage k (m+1) (d+1) (Λ) (χ) B x J q
  let join := ((etaleModuleInverseImageCompIso (Λ) opn (O).ι).app H).symm ≪≫
    eqToIso (congrArg (fun t ↦ (etaleModuleInverseImage.{0,0} (Λ) t).obj H) comp)
  let ev := Polynomial.aeval (R:=k) (P₀)
  let lv (r : T₀) := phaseLevelSheaf (Λ) (χ) B h₀ x r
  have phase₀ : phase (P₀) ≅ L :=
    (nonempty_etaleModuleInverseImage_artinSchreierLevelSheaf_iso_of_basePoint (Polynomial k)
      (Λ) (χ) B (schemeSizeBelow_spec_polynomial k B) ev h₀ o x (fibreLift (k:=k) (ev Polynomial.X) x)).some ≪≫
      eqToIso (congrArg lv (Polynomial.aeval_X _))
  let I := etaleModuleInverseImage.{0,0} (Λ) (b)
  have e : I.obj L ≅ phase F := I.mapIso phase₀.symm ≪≫
    affineFourierPhase_pullback k (Λ) (χ) B o (α) (P₀) ≪≫
    eqToIso (congrArg (fun r : T ↦ phase r) (familyCoefficients_phase k F degree))
  have sq : IsPullback (b) (f) (p) (a) := (isPullback_SpecMap_of_isPushout _ _ _ _
    (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map (a₀).toRingHom (Fin (m+1)))).flip
  let D := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} (Λ) (Spec (.of (T)))) 0
  let W := D.obj (phase F)
  let c := (derivedLowerShriekCompactificationIsoUniv (f) (J.baseChange sq) j (Λ)).app
    ⟨W,isTorsionPlus_of_finite (Λ) (Spec (.of (T))) W⟩
  let iso := (relativeCompactBaseChangeIso (Λ) J sq L q).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor _ (q:ℤ)).mapIso
      ((derivedLowerShriek.{0,0} (f) (J.baseChange sq) (Λ)).mapIso (D.mapIso e) ≪≫ c)
  exact join ≪≫ iso

include degree in
/-- Any affine polynomial family landing in the smooth-leading-form open
has lisse actual compact direct images of the original character in every
positive precision and every nonnegative degree. -/
theorem affineSmoothLeadingOrderRows (odd : ringChar k ≠ 2) (tame : (d+1).Coprime (ringChar k))
    (good : Set.range (a).base ⊆ (O).carrier) (q : ℕ) :
    IsFiniteTypeLocallyConstant (Λ) (Spec (.of A)).smallEtaleTopology
      (relativeCompactCohomology (Λ) (f) j (phase F) q) :=
  isFiniteTypeLocallyConstant_congr _ _ (affineSmoothOrderRowIso k m d F degree ι ψ n B o j good q)
    (isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom (affineSmoothParameter k m d F good) _ _
      (smoothLeadingOrderRows k m d ι ψ n B (x₀) (J₀) odd tame q))

end DimensionGrowth.WeilDeformation
