/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleCoverLimit
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneUnitDeckOperators
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-! Integral Weil weights for the canonical compact-support Frobenius of
the signed sheaf on any affine unit chart over a finite field. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open scoped TensorProduct
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier BettiPhaseGraph EtaleLinearHom
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
private theorem isoEnd_charpoly {K : Type} [Field K] {U V : ModuleCat.{1} K} [Module.Finite K U] [Module.Finite K V]
    (c : U ≅ V) (a : U ⟶ U) (b : V ⟶ V) (h : a ≫ c.hom = c.hom ≫ b) : a.hom.charpoly = b.hom.charpoly := by
  have conj : c.toLinearEquiv.conj a.hom = b.hom := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := c.toLinearEquiv.surjective y
    change c.toLinearEquiv (a.hom (c.toLinearEquiv.symm (c.toLinearEquiv x))) = b.hom (c.toLinearEquiv x)
    rw [LinearEquiv.symm_apply_apply]
    exact ConcreteCategory.congr_hom h x
  rw [← conj,LinearEquiv.charpoly_conj]

private theorem finite_extension {K L : Type} [Field K] [Field L] (σ : K →+* L)
    (V : ModuleCat.{1} K) [Module.Finite K V] : Module.Finite L ((ModuleCat.extendScalars.{0,0,1} σ).obj V) := by
  let := σ.toAlgebra
  exact inferInstanceAs (Module.Finite L (L ⊗[K] V))

private theorem extension_charpoly {K L : Type} [Field K] [Field L] (σ : K →+* L) {V : ModuleCat.{1} K}
    [Module.Finite K V] [Module.Finite L ((ModuleCat.extendScalars.{0,0,1} σ).obj V)] (t : V ⟶ V) :
    (((ModuleCat.extendScalars.{0,0,1} σ).map t).hom).charpoly = t.hom.charpoly.map σ := by
  let := σ.toAlgebra
  exact t.hom.charpoly_baseChange L

private theorem isoCompare_fromSource {C : Type*} [Category* C] {U V W : C}
    (e : U ≅ V) (t : U ≅ W) {a : U ⟶ U} {b : V ⟶ V} {c : W ⟶ W}
    (he : a ≫ e.hom = e.hom ≫ b) (ht : a ≫ t.hom = t.hom ≫ c) :
    b ≫ (e.symm ≪≫ t).hom = (e.symm ≪≫ t).hom ≫ c := by
  apply (cancel_epi e.hom).mp
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc,← he,Category.assoc,Iso.hom_inv_id_assoc,ht]

variable {k F A : Type} [Field k] [Fintype k] [Field F] [Fintype F] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra F A] [Algebra.FiniteType F A] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (r s : A) (unit : IsUnit s) (two : IsUnit (2:A)) (odd : ringChar k ≠ 2)
    (J : CompactificationOf (Over.mk (Spec.algebraMap F A))) (d : ℤ)
    (p q : ℕ) [Fact p.Prime] [CharP F p] (card : Fintype.card F=p^q) (hp : 2 ≠ p)
local notation "f" => Spec.algebraMap F A
local notation "B" => unitDeckSite k r s
local notation "X₀" => unitDeckSource k r s
local notation "Y₀" => unitDeckTarget k r s
local notation "π" => unitDeckProjection k r s
local notation "P₀" => coverPermutationSystem (π)
local notation "V" => LAdicSheaf.rationalGeometricCompactlySupportedCohomology (B) (Y₀) 2 (f) J (Alg F) (P₀) d
local notation "Fr₀" => LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (B) (Y₀) 2 (f) J (Alg F) p q card (P₀) d
local notation "et₂" => (KummerSign.cover_finiteEtale s unit two).1
local notation "quad" => KummerSign.permutationSheaf s (et₂) (Integral k)
local notation "T" => universalPermutationTower (k := k) r ⋙ tensorCoefficientRight (quad)
local notation "S₁" => signedTower (k := k) r s (et₂)
local notation "E₁" => stacksTowerRealization (Ω := Alg F) (f) J d ι ψ
local notation "w" => stacksTowerFrobenius (Ω := Alg F) (f) J d ι ψ p q card
local notation "ext₁" => ModuleCat.extendScalars.{0,0,1} (algebraMap ℚ_[2] Coeff)
local notation "emb" => ι.comp (algebraMap ℚ_[2] Coeff)
local notation "c" => coverFunctionRationalIso (π) (f) J (Alg F) d
local notation "b₁" => universalCoverFrobeniusIso (Ω := Alg F) ι ψ r s unit two (f) J d
local notation "sr" => jointPermutationRetract r s (et₂) odd (E₁)

include card hp odd in
/-- All degrees, including negative ones, use the actual signed arithmetic
operator. The compactification is arbitrary. -/
theorem affineSignedStacksFrobenius_weights :
    ∃ _ : Module.Finite Coeff ((E₁).obj (S₁)), ∀ z : ℂ, ((((w).app (S₁)).hom.charpoly).map ι).IsRoot z →
      ∃ n : ℤ, n ≤ d ∧ IsAlgebraic ℚ z ∧ ‖z‖ = (Fintype.card F : ℝ)^((n : ℝ)/2) := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing F A
  obtain ⟨fin,et⟩ := unitDeckCover_finiteEtale k r s unit two
  let : IsFinite ((B).inclusion.map (π)) := fin
  let : Etale ((B).inclusion.map (π)) := et
  let : IsNoetherian (Y₀).obj := isNoetherian_Spec.mpr inferInstance
  have : IsLocallyNoetherian ((B).inclusion.obj (Y₀)) := inferInstanceAs (IsLocallyNoetherian (Y₀).obj)
  have : IsLocallyNoetherian (X₀).obj := LocallyOfFiniteType.isLocallyNoetherian ((B).inclusion.map (π))
  let : IsNoetherian (X₀).obj := { toCompactSpace := inferInstanceAs (CompactSpace (Spec (.of (deckPairRing k r s)))) }
  let : LocallyOfFiniteType (f) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  let := arithmeticCompact_finite (B) (Y₀) (f) J p q card hp (P₀) d
  have : Module.Finite Coeff ((ext₁).obj (V)) := finite_extension _ _
  let j := ((ext₁).mapIso (c)).symm ≪≫ (b₁)
  have : Module.Finite Coeff ((E₁).obj (T)) := Module.Finite.equiv j.toLinearEquiv
  have : Module.Finite Coeff ((E₁).obj (S₁)) := Module.Finite.of_injective (sr).i.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  refine ⟨inferInstance,?_⟩
  intro z root
  have hc := coverFunctionRationalIso_frobenius (π) (f) J (Alg F) d p q card
  have hb := universalCoverFrobeniusIso_commutes (Ω := Alg F) ι ψ r s unit two (f) J d p q card
  have hw : (ext₁).map (Fr₀) ≫ j.hom = j.hom ≫ (w).app (T) := by
    apply isoCompare_fromSource ((ext₁).mapIso (c)) (b₁) _ hb
    exact ((ext₁).map_comp _ _).symm.trans ((congrArg (ext₁).map hc).trans ((ext₁).map_comp _ _))
  have base := extension_charpoly (algebraMap ℚ_[2] Coeff) (Fr₀)
  have whole : (((w).app (T)).hom.charpoly).map ι = arithmeticCompactPolynomial (B) (Y₀) (f) J p q card hp (emb) (P₀) d := by
    rw [← isoEnd_charpoly j _ _ hw,base,Polynomial.map_map]
    rfl
  let h := retractFrobenius_stable (sr) _ _ (jointPermutationRetract_frobenius r s (et₂) odd (E₁) (w))
  have dvd : ((w).app (S₁)).hom.charpoly ∣ ((w).app (T)).hom.charpoly := by
    rw [stacksJointPermutationFrobenius_charpoly (Ω := Alg F) (f) J d ι ψ p q card r s (et₂) odd,
      LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ _ ((w).app (T)).hom h]
    exact dvd_mul_right ..
  have root' := root.dvd (Polynomial.map_dvd ι dvd)
  rw [whole] at root'
  exact (coverPermutationSystem_spectrum (π) (f) (emb) J p q card hp d).2.1 z
    ((Polynomial.mem_roots ((Fr₀).hom.charpoly_monic.map (emb)).ne_zero).mpr root')

end DimensionGrowth.Deligne
