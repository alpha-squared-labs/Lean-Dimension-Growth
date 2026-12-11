/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneCutRootTransport
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksOpenLevelFinite
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksLocalSpectrum
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneAffineCutFiniteness

/-! An open in an affine unit chart whose complementary affine closed
scheme carries the restricted functions has actual integral signed weights
in the same cohomological degrees as its own compact character module. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EtaleCompactSections EtaleLinearHom BettiPhaseGraph EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable {k F A B : Type} [Field k] [Fintype k] [Field F] [Fintype F] [CommRing A] [Nontrivial A]
  [Algebra F A] [Algebra.FiniteType F A] [Algebra k A] [CommRing B] [Nontrivial B]
  [Algebra F B] [Algebra.FiniteType F B] [Algebra k B] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A)
  (unit : IsUnit u) (two : IsUnit (2:A)) (odd : ringChar k ≠ 2) (p q : ℕ) [Fact p.Prime] [CharP F p]
  (card : Fintype.card F = p ^ q) (hp : 2 ≠ p) (h : A →+* B) (scalars : ∀ x, h (algebraMap k A x) = algebraMap k B x)
local notation "Λ" => Integral k
local notation "sp" => stacksCharacterLimit ι ψ
local notation "up" X:arg => sheafCompose (Scheme.smallEtaleTopology X) (ModuleCat.uliftFunctor.{1,0} (Λ))
local notation "f" => Spec.algebraMap F A
local notation "z" => Spec.map (CommRingCat.ofHom h)
local notation "X" => Spec (.of A)
local notation "Y" => Spec (.of B)
variable (J : CompactificationOf (Over.mk (Spec.algebraMap F A))) (O : (Spec (.of A)).Opens)
  [IsClosedImmersion (Spec.map (CommRingCat.ofHom h))] (factor : Spec.map (CommRingCat.ofHom h) ≫ Spec.algebraMap F A = Spec.algebraMap F B)
  (comp : Set.range O.ι.base = (Set.range (Spec.map (CommRingCat.ofHom h)).base)ᶜ)
local notation "et₀" => (cover_finiteEtale u unit two).1
local notation "unit₁" => unit.map h
local notation "two₁" => (show IsUnit (2:B) from by simpa only [map_ofNat] using two.map h)
local notation "et₁" => (cover_finiteEtale (h u) (unit₁) (two₁)).1
local notation "T" => signedTower (k:=k) r u (et₀)
local notation "T'" => signedTower (k:=k) (h r) (h u) (et₁)
local notation "D" => (T) ⋙ (up (X))
local notation "C" => (D) ⋙ etaleModuleClosedPart (Λ) (z)
local notation "A₁" => (D) ⋙ etaleModuleOpenPart (Λ) O.ι
local notation "H" i:arg => compactSupportSheafCohomology (Λ) (f) J (Alg F) i
local notation "Fr" i:arg => compactSupportSheafFrobenius (Λ) (f) J (Alg F) p q card i
local notation "Hz" i:arg => compactSupportSheafCohomology (Λ) ((z) ≫ (f)) (J.restrictClosed (z)) (Alg F) i
local notation "Fz" i:arg => compactSupportSheafFrobenius (Λ) ((z) ≫ (f)) (J.restrictClosed (z)) (Alg F) p q card i

local notation "roots" v:arg i:arg => compactFrobeniusRoots ι ψ (Functor.whiskerLeft v (Fr (i:ℤ)))
local notation "rootsZ" i:arg => compactFrobeniusRoots ι ψ (Functor.whiskerLeft ((T') ⋙ (up (Y))) (Fz (i:ℤ)))
include factor comp scalars odd hp in
theorem affineSignedOpenPowers (twoF : IsUnit (2:Alg F)) (d m : ℕ) (dim : topologicalKrullDim (X) ≤ d) :
    alternatingRootPowers d m (fun i ↦ roots (A₁) i) =
    alternatingRootPowers d m (fun i ↦ roots (D) i) - alternatingRootPowers d m (fun i ↦ rootsZ i) := by
  have : LocallyOfFiniteType (f) := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType F A))
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing F B
  have : IsNoetherian (Y) := isNoetherian_Spec.mpr inferInstance
  let c := signedTower_baseChange (k:=k) h scalars r u (h r) (h u) rfl rfl (et₀) (et₁)
  have eqZ (i : ℕ) : (roots (C) i) = rootsZ i :=
    compactFrobeniusRoots_iso ι ψ _ _ (closedAffineTowerComparison (Ω':=Alg F) (f) J O (z) comp (T) (T') c (i:ℤ))
      (closedAffineTowerComparison_frobenius (Ω':=Alg F) p q card (f) J O (z) comp (T) (T') c (i:ℤ))
  simp_rw [← eqZ]
  have lx := affineSignedLevel_finite_over (k:=k) r u unit two twoF (f) rfl J
  have lz := affineSignedClosedLevel_finite r u unit two h scalars J O factor comp twoF
  have lu (i : ℤ) (n : ℕᵒᵖ) : Finite (((A₁) ⋙ (H i)).obj n) := by
    have : Finite ((H (i-1)).obj ((etaleModuleClosedPart (Λ) (z)).obj ((D).obj n))) := lz (i-1) n
    have : Finite ((H i).obj ((D).obj n)) := lx i n
    exact stacksOpenLevel_finite (Ω:=Alg F) (f) J p q card (z) O.ι comp (D) (i-1) i (by omega) n
  have fX (i : ℤ) : Module.Finite Coeff ((sp).obj ((D) ⋙ (H i))) := (affineSignedChart_weights ι ψ r u unit two odd p q card hp (f) rfl J i).choose
  have fZ (i : ℤ) : Module.Finite Coeff ((sp).obj ((C) ⋙ (H i))) := (affineSignedClosedChart_weights ι ψ r u unit two odd p q card hp h scalars J O factor comp i).choose
  have fU (i : ℤ) : Module.Finite Coeff ((sp).obj ((A₁) ⋙ (H i))) := (affineSignedOpenChart_weights ι ψ r u unit two odd p q card hp h scalars J O factor comp twoF i).choose
  have cX (i : ℤ) : Module.Finite ℂ ((stacksComplexCharacterLimit ι ψ).obj ((D) ⋙ (H i))) := stacksComplexTower_finite ι ψ _
  have cZ (i : ℤ) : Module.Finite ℂ ((stacksComplexCharacterLimit ι ψ).obj ((C) ⋙ (H i))) := stacksComplexTower_finite ι ψ _
  have cU (i : ℤ) : Module.Finite ℂ ((stacksComplexCharacterLimit ι ψ).obj ((A₁) ⋙ (H i))) := stacksComplexTower_finite ι ψ _
  have ann (n : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 ((D).obj n) = 0 :=
    ⟨2^n.unop,by positivity,coefficientAnnihilator_map (up (X)) (coefficientAnnihilator_map
      (tensorCoefficientRight (signSheaf u (et₀) (Λ))) (fourierIntegralLevelDiagram_annihilator (k:=k) r n.unop))⟩
  have toComplex (V : ℕᵒᵖ ⥤ EtaleModules.{0,0} (Integral k) (Spec (.of A))) (i : ℕ)
      [Module.Finite Coeff ((sp).obj (V ⋙ (H (i:ℤ))))] [Module.Finite ℂ ((stacksComplexCharacterLimit ι ψ).obj (V ⋙ (H (i:ℤ))))] :
      (roots V i) = (((stacksComplexCharacterLimit ι ψ).map (Functor.whiskerLeft V (Fr (i:ℤ)))).hom.charpoly).roots := by
    rw [compactFrobeniusRoots_eq]
    exact stacksTowerRoots_eq_complex ι ψ (Ω:=Alg F) (f) J p q card V (i:ℤ)
  simp only [alternatingRootPowers,toComplex]
  exact stacksBoundedSignedOpen_powerTrace ι ψ (Ω:=Alg F) (f) J p q card (z) O.ι comp (D) lu lx lz d dim ann m

end DimensionGrowth.Deligne
