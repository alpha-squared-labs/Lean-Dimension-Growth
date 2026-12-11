/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneAffineClosedWeights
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

include factor comp scalars odd hp in
theorem affineSignedClosedChart_weights (i : ℤ) : hasWeightsAt ι ψ (Functor.whiskerLeft (C) (Fr i)) (Fintype.card F) i := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing F B
  have : IsNoetherian (Y) := isNoetherian_Spec.mpr inferInstance
  let c := signedTower_baseChange (k:=k) h scalars r u (h r) (h u) rfl rfl (et₀) (et₁)
  let e := closedAffineTowerComparison (Ω':=Alg F) (f) J O (z) comp (T) (T') c i
  apply hasWeightsAt_of_iso ι ψ _ _ e (closedAffineTowerComparison_frobenius (Ω':=Alg F) p q card (f) J O (z) comp (T) (T') c i)
  exact affineSignedChart_weights ι ψ (h r) (h u) (unit₁) (two₁) odd p q card hp ((z) ≫ (f)) factor (J.restrictClosed (z)) i

theorem affineSignedLevel_finite_over {V : Type} [CommRing V] [Nontrivial V] [Algebra k V] [Algebra F V] [Algebra.FiniteType F V]
    (R S : V) (unitV : IsUnit S) (twoV : IsUnit (2:V)) (twoF : IsUnit (2:Alg F))
    (π : Spec (.of V) ⟶ Spec (.of F)) (fac : π = Spec.algebraMap F V) (K : CompactificationOf (Over.mk π)) (i : ℤ) (n : ℕᵒᵖ) :
    Finite (((signedTower (k:=k) R S (cover_finiteEtale S unitV twoV).1 ⋙ (up (Spec (.of V)))) ⋙
      compactSupportSheafCohomology (Λ) π K (Alg F) i).obj n) := by
  subst π
  exact affineSignedCutLevel_finite (Ω:=Alg F) R S unitV twoF _ K (.retain) i n

include factor comp scalars in
theorem affineSignedClosedLevel_finite (twoF : IsUnit (2:Alg F)) (i : ℤ) (n : ℕᵒᵖ) :
    Finite (((C) ⋙ (H i)).obj n) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing F B
  have : IsNoetherian (Y) := isNoetherian_Spec.mpr inferInstance
  let c := signedTower_baseChange (k:=k) h scalars r u (h r) (h u) rfl rfl (et₀) (et₁)
  let e := (closedAffineTowerComparison (Ω':=Alg F) (f) J O (z) comp (T) (T') c i).app n
  have fin : Finite ((((T') ⋙ (up (Y))) ⋙ (Hz i)).obj n) :=
    affineSignedLevel_finite_over (k:=k) (h r) (h u) (unit₁) (two₁) twoF ((z) ≫ (f)) factor (J.restrictClosed (z)) i n
  exact Finite.of_injective _ e.toLinearEquiv.injective

include factor comp scalars odd hp in
theorem affineSignedOpenChart_weights (twoF : IsUnit (2:Alg F)) (i : ℤ) :
    hasWeightsAt ι ψ (Functor.whiskerLeft (A₁) (Fr i)) (Fintype.card F) i := by
  obtain ⟨finX,hX⟩ := affineSignedChart_weights ι ψ r u unit two odd p q card hp (f) rfl J i
  obtain ⟨finZ,hZ⟩ := affineSignedClosedChart_weights ι ψ r u unit two odd p q card hp h scalars J O factor comp (i-1)
  let levels := affineSignedClosedLevel_finite r u unit two h scalars J O factor comp twoF (i-1)
  have finU := stacksSignedOpen_finite ι ψ (Ω:=Alg F) (f) J p q card (z) O.ι comp (D) (i-1) i (by omega) levels
  refine ⟨finU,?_⟩
  intro α ha
  have hv := stacksSignedOpen_root ι ψ (Ω:=Alg F) (f) J p q card (z) O.ι comp (D) (i-1) i (by omega) levels (Polynomial.isRoot_of_mem_roots ha)
  rcases hv with hZ'|hX'
  · obtain ⟨w,le,hw⟩ := hZ _ ((Polynomial.mem_roots (Polynomial.map_ne_zero (LinearMap.charpoly_monic _).ne_zero)).mpr hZ')
    exact ⟨w,by omega,hw⟩
  · exact hX _ ((Polynomial.mem_roots (Polynomial.map_ne_zero (LinearMap.charpoly_monic _).ne_zero)).mpr hX')

end DimensionGrowth.Deligne
