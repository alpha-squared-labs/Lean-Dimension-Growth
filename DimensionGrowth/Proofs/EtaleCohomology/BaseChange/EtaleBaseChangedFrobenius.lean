/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFrobeniusRestrictionMap

/-! Frobenius on a cartesian model of a scheme after extending a finite
ground field. The two projections characterize the geometric Frobenius
and the inverse action on constants. Stacks 03SR compares their base
change functors on the small étale site. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.EtaleSiteComparison
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
  {X T : Scheme.{0}} {f : X ⟶ Spec (.of k)} {π : T ⟶ X} {b : T ⟶ Spec (.of Ω)}
  (sq : IsPullback π b f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
  (p e : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ e)
local notation "geo" => (geometricFrobenius (Over.mk f) p e hcard).left
local notation "hT" => isInCharacteristic_of_over (p := p) (Over.mk (π ≫ f))

/-- The base change of Stacks 03SQ to the chosen cartesian model. -/
def baseChangedGeometricFrobenius : T ⟶ T :=
  sq.lift (π ≫ geo) b ((Category.assoc _ _ _).trans ((congrArg (π ≫ ·)
    (Over.w (geometricFrobenius (Over.mk f) p e hcard))).trans sq.w))

/-- The base change of an automorphism of the constants, fixing the
projection to the original scheme. -/
def baseChangedConstantMap (τ : Ω ≃ₐ[k] Ω) : T ⟶ T :=
  sq.lift π (b ≫ Spec.map (CommRingCat.ofHom τ.toRingHom)) (by
    have fixed : τ.toRingHom.comp (algebraMap k Ω) = algebraMap k Ω := RingHom.ext τ.commutes
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, fixed]
    exact sq.w)

omit [Fintype k] in
/-- Opposite automorphisms of constants give inverse morphisms on the base change. -/
theorem baseChangedConstantMap_inv (τ : Ω ≃ₐ[k] Ω) :
    baseChangedConstantMap sq τ ≫ baseChangedConstantMap sq τ.symm = 𝟙 T := by
  apply sq.hom_ext
  · simp only [baseChangedConstantMap, Category.assoc, IsPullback.lift_fst, Category.id_comp]
  · simp only [baseChangedConstantMap, Category.assoc, IsPullback.lift_snd, Category.id_comp,
      IsPullback.lift_snd_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hinv : τ.toRingHom.comp τ.symm.toRingHom = RingHom.id Ω := RingHom.ext τ.apply_symm_apply
    rw [hinv, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]

/-- The deck transformation of the geometric base change induced by an
automorphism of the extension field. -/
def baseChangedConstantIso (τ : Ω ≃ₐ[k] Ω) : T ≅ T where
  hom := baseChangedConstantMap sq τ
  inv := baseChangedConstantMap sq τ.symm
  hom_inv_id := baseChangedConstantMap_inv sq τ
  inv_hom_id := baseChangedConstantMap_inv sq τ.symm

omit [Fintype k] in
/-- The deck transformation preserves the projection to the arithmetic scheme. -/
theorem baseChangedConstantIso_projection (τ : Ω ≃ₐ[k] Ω) :
    (baseChangedConstantIso sq τ).hom ≫ π = π := sq.lift_fst _ _ _

theorem absolutePower_naturality {Y Z : Scheme.{0}} (v : Y ⟶ Z)
    (hY : IsInCharacteristic Y p) (hZ : IsInCharacteristic Z p) (m : ℕ) :
    absoluteFrobeniusPow Y p hY m ≫ v = v ≫ absoluteFrobeniusPow Z p hZ m := by
  induction m with
  | zero => simp [absoluteFrobeniusPow]
  | succ m ih =>
    change (absoluteFrobenius Y p hY ≫ absoluteFrobeniusPow Y p hY m) ≫ v =
      v ≫ absoluteFrobenius Z p hZ ≫ absoluteFrobeniusPow Z p hZ m
    rw [Category.assoc, ih, ← Category.assoc, absoluteFrobenius_naturality v p hY hZ, Category.assoc]

variable [CharP Ω p] (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ x, σ x = x ^ Fintype.card k)

include hcard hσ in
omit [CharP k p] in
private theorem absolutePower_spec :
    absoluteFrobeniusPow (Spec (.of Ω)) p (isInCharacteristic_spec Ω p) e =
      Spec.map (CommRingCat.ofHom σ.toRingHom) := by
  apply ext_to_Spec
  change (Scheme.ΓSpecIso (.of Ω)).inv ≫ (absoluteFrobeniusPow _ p _ e).appTop =
    (Scheme.ΓSpecIso (.of Ω)).inv ≫ (Spec.map (CommRingCat.ofHom σ.toRingHom)).appTop
  rw [← Scheme.ΓSpecIso_inv_naturality]
  ext x
  change (absoluteFrobeniusPow _ p _ e).appTop ((Scheme.ΓSpecIso (.of Ω)).inv x) =
    (Scheme.ΓSpecIso (.of Ω)).inv (σ x)
  rw [hσ, hcard, map_pow, absoluteFrobenius_pow_appTop_apply]

include hσ in
/-- For every scheme and cartesian model, the geometric Frobenius over the
extended field factors through inverse q-power on the constants and the
absolute q-power map of the total scheme. -/
theorem baseChangedGeometricFrobenius_eq :
    baseChangedGeometricFrobenius sq p e hcard =
      baseChangedConstantMap sq σ.symm ≫ absoluteFrobeniusPow T p (hT) e := by
  apply sq.hom_ext
  · rw [baseChangedGeometricFrobenius, IsPullback.lift_fst, Category.assoc,
      absolutePower_naturality p π (hT) (isInCharacteristic_of_over (Over.mk f)) e,
      ← Category.assoc, baseChangedConstantMap, IsPullback.lift_fst]
    rfl
  · rw [baseChangedGeometricFrobenius, IsPullback.lift_snd, Category.assoc,
      absolutePower_naturality p b (hT) (isInCharacteristic_spec Ω p) e,
      absolutePower_spec p e hcard σ hσ, ← Category.assoc, baseChangedConstantMap, IsPullback.lift_snd,
      Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hinv : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id Ω := RingHom.ext σ.symm_apply_apply
    rw [hinv, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]

/-- On the small étale site the absolute factor is removed by the
canonical relative Frobenius of each neighbourhood. -/
def absoluteDeckSiteIso {S : Scheme.{0}} (a g : S ⟶ S) (p : ℕ) [Fact p.Prime]
    (hS : IsInCharacteristic S p) {n : ℕ} (hn : n ≠ 0)
    (w : g = a ≫ absoluteFrobeniusPow S p hS n) :
    smallEtaleBaseChange g ≅ smallEtaleBaseChange a :=
  eqToIso (congrArg smallEtaleBaseChange w) ≪≫ smallEtaleBaseChangeComp _ _ ≪≫
    Functor.isoWhiskerRight (absoluteFrobeniusPowEtaleSiteIso S p hS hn).symm _ ≪≫ Functor.leftUnitor _

/-- The same factorization on étale neighbourhoods, using Stacks' canonical
relative Frobenius isomorphism for the absolute factor. -/
def baseChangedGeometricFrobeniusSiteIso :
    smallEtaleBaseChange (baseChangedGeometricFrobenius sq p e hcard) ≅
      smallEtaleBaseChange (baseChangedConstantMap sq σ.symm) := by
  have he : e ≠ 0 := by rintro rfl; exact Fintype.one_lt_card.ne' hcard
  exact absoluteDeckSiteIso _ _ p (hT) he (baseChangedGeometricFrobenius_eq sq p e hcard σ hσ)

/-- Over a perfect extension the comparison uses the inverse of the
canonical arithmetic Frobenius of Stacks 03SU. -/
def perfectFieldGeometricFrobeniusSiteIso [PerfectRing Ω p] :
    smallEtaleBaseChange (baseChangedGeometricFrobenius sq p e hcard) ≅
      smallEtaleBaseChange (baseChangedConstantMap sq (arithmeticFrobenius k Ω p e hcard).symm) :=
  baseChangedGeometricFrobeniusSiteIso sq p e hcard _ (arithmeticFrobenius_apply k Ω p e hcard)

/-- For arbitrary sheaf coefficients, the inverse image by geometric
Frobenius is restriction by the inverse q-power deck transformation. -/
def baseChangedFrobeniusInverseImageIso (A : Type*) [Category* A]
    [HasLimitsOfSize.{0,0} A] [HasColimitsOfSize.{0,0} A] [HasWeakSheafify T.smallEtaleTopology A] :
    arithmeticPullback (baseChangedGeometricFrobenius sq p e hcard) A ≅
      isoRestriction (baseChangedConstantIso sq σ.symm) A :=
  restrictionInverseImageIso _ _ (baseChangedGeometricFrobeniusSiteIso sq p e hcard σ hσ) A

open CategoryTheory.Abelian
local notation "φ" => baseChangedGeometricFrobenius sq p e hcard
local notation "δ" => baseChangedConstantIso sq σ.symm
local notation "Ab" => AddCommGrpCat.{1}
variable [HasSheafify T.smallEtaleTopology Ab] [HasExt.{1} (Sheaf T.smallEtaleTopology Ab)]

/-- On a geometric base change, the canonical Stacks cohomological pullback
by the full Frobenius agrees with the inverse action on constants. -/
theorem baseChangedFrobenius_restriction (F : Sheaf T.smallEtaleTopology Ab)
    (i : ℕ) (x : F.H.{1} i) :
    Sheaf.H.map ((baseChangedFrobeniusInverseImageIso sq p e hcard σ hσ Ab).hom.app F) i
      (Sheaf.H.map ((arithmeticPullbackStacksIso (φ) Ab).inv.app F) i
        (etaleCohomologyRestrictionMap.{0,0,1} (φ) F i x)) =
      Sheaf.H.pullback (isoRestriction (δ) Ab)
        (isoRestrictionConstant (δ) Ab (AddCommGrpCat.of (ULift.{1} ℤ))) F i x := by
  rw [← Sheaf.H.map_comp_apply, baseChangedFrobeniusInverseImageIso, restrictionInverseImageIso_eq,
    NatTrans.comp_app, Iso.inv_hom_id_app_assoc]
  exact stacksRestrictionMap_eq_isoPullback _ _ _ F i x

end DimensionGrowth.EtaleSiteComparison
