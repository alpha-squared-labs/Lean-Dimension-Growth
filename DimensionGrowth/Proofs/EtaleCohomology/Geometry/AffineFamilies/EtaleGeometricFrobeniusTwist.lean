/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleBaseChangeTwistSections
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleModuleDescentTranspose

/-! Geometric Frobenius descent on an arithmetic sheaf and the
base-change twist of Stacks 03SR. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.EtaleSiteComparison
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "B" f:arg => smallEtaleBaseChange f

private theorem etale_comp_left {T : Scheme.{0}} {U V W : T.Etale} (h : U ⟶ V) (l : V ⟶ W) :
    (h ≫ l).left = h.left ≫ l.left := rfl

/-- The comparison removing the absolute factor recovers the first
projection after composing with the absolute power on the neighbourhood. -/
theorem absoluteDeckSiteIso_fst {T : Scheme.{0}} (a g : T ⟶ T) (p : ℕ) [Fact p.Prime]
    (hT : IsInCharacteristic T p) {n : ℕ} (hn : n ≠ 0)
    (w : g = a ≫ absoluteFrobeniusPow T p hT n) (V : T.Etale) :
    ((absoluteDeckSiteIso a g p hT hn w).hom.app V).left ≫ pullback.fst V.hom a ≫
      absoluteFrobeniusPow V.left p (isInCharacteristic_of_hom V.hom p hT) n = pullback.fst V.hom g := by
  subst g
  let F := absoluteFrobeniusPow T p hT n
  let u := (absoluteFrobeniusPowEtaleSiteIso T p hT hn).app V
  let c := (smallEtaleBaseChangeComp a F).hom.app V
  have h₁ := smallEtaleBaseChange_map_left_fst a u.inv
  have hu := absoluteFrobeniusPowEtaleSiteIso_hom_app_left_fst T p hT hn V
  have hi : u.inv.left ≫ absoluteFrobeniusPow V.left p (isInCharacteristic_of_hom V.hom p hT) n =
      pullback.fst V.hom F := by
    change u.hom.left ≫ pullback.fst V.hom F = _ at hu
    rw [← hu, ← Category.assoc]
    have hh : u.inv.left ≫ u.hom.left = 𝟙 _ := congrArg (fun m ↦ m.left) u.inv_hom_id
    rw [hh, Category.id_comp]
  have hc := smallEtaleBaseChangeComp'_fst_fst a F (a ≫ F) rfl V
  change c.left ≫ _ ≫ _ = _ at hc
  simp only [absoluteDeckSiteIso, eqToIso_refl, Iso.trans_hom, Iso.refl_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom, Functor.leftUnitor_hom_app,
    Category.id_comp, etale_comp_left, Category.assoc]
  change c.left ≫ ((B a).map u.inv).left ≫ pullback.fst V.hom a ≫ _ = _
  rw [reassoc_of% h₁, hi]
  exact hc

variable {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
  {Y T : Scheme.{0}} {f : Y ⟶ Spec (.of k)} {π : T ⟶ Y} {b : T ⟶ Spec (.of Ω)}
  (sq : IsPullback π b f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
  (p n : ℕ) [Fact p.Prime] [CharP k p] [CharP Ω p] (hcard : Fintype.card k = p ^ n)
  (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ x, σ x = x ^ Fintype.card k)
local notation "g" => baseChangedGeometricFrobenius sq p n hcard
local notation "a" => baseChangedConstantIso sq σ.symm
local notation "e" => baseChangedGeometricFrobeniusSiteIso sq p n hcard σ hσ
local notation "ha" => baseChangedConstantIso_projection sq σ.symm
local notation "b₀" => (geometricFrobenius (Over.mk f) p n hcard).left
local notation "i" => geometricFrobeniusEtaleSiteIso (Over.mk f) p n hcard
local notation "w" => (sq.lift_fst (π ≫ (b₀)) b _ : (g) ≫ π = π ≫ (b₀))

/-- On a neighbourhood pulled back from the arithmetic scheme the two
descriptions of Frobenius give the same map of étale schemes. -/
theorem geometricFrobeniusTwist_siteMap (V : Y.Etale) :
    moduleDeckSiteMap (g) (a) (e) ((B π).obj V) ≫
        (deckNeighbourhood π (a).symm (inv_over π (a) (ha)) V).hom =
      baseChangeTwistSiteMap π (g) (b₀) (w) (i) V := by
  let Z := (B π).obj V
  let d := moduleDeckSiteMap (g) (a) (e) Z
  let v := (deckNeighbourhood π (a).symm (inv_over π (a) (ha)) V).hom
  let s := (smallEtaleBaseChangeComp' (g) π ((g) ≫ π) rfl).app V
  let t := (smallEtaleBaseChangeComp' π (b₀) ((g) ≫ π) (w)).app V
  let u := (i).app V
  change d ≫ v = s.inv ≫ t.hom ≫ (B π).map u.inv
  rw [← Category.assoc, ← Functor.mapIso_inv, Iso.eq_comp_inv]
  let lhs := (d ≫ v) ≫ (B π).map u.hom
  let rhs := s.inv ≫ t.hom
  change lhs = rhs
  apply smallEtaleBaseChange_hom_ext π
  apply pullback.hom_ext
  · let hT := isInCharacteristic_of_over (p := p) (Over.mk (π ≫ f))
    let hY := isInCharacteristic_of_over (p := p) (Over.mk f)
    let hZ := isInCharacteristic_of_hom Z.hom p hT
    let hV := isInCharacteristic_of_hom V.hom p hY
    have hn : n ≠ 0 := by rintro rfl; exact Fintype.one_lt_card.ne' hcard
    have hd : d.left ≫ absoluteFrobeniusPow Z.left p hZ n = pullback.fst Z.hom (g) := by
      rw [show d.left = _ from moduleDeckSiteMap_left (g) (a) (e) Z, Category.assoc]
      exact absoluteDeckSiteIso_fst _ _ p hT hn (baseChangedGeometricFrobenius_eq sq p n hcard σ hσ) Z
    have hv := deckNeighbourhood_fst π (a).symm (inv_over π (a) (ha)) V
    change v.left ≫ pullback.fst V.hom π = pullback.fst V.hom π at hv
    have hu := geometricFrobeniusEtaleSiteIso_hom_app_left_fst (Over.mk f) p n hcard V
    change u.hom.left ≫ _ = absoluteFrobeniusPow V.left p hV n at hu
    have hs := smallEtaleBaseChangeComp'_fst_fst (g) π ((g) ≫ π) rfl V
    have ht := smallEtaleBaseChangeComp'_fst_fst π (b₀) ((g) ≫ π) (w) V
    change s.hom.left ≫ pullback.fst Z.hom (g) ≫ pullback.fst V.hom π = _ at hs
    change t.hom.left ≫ _ ≫ _ = _ at ht
    have hs' : s.inv.left ≫ pullback.fst V.hom ((g) ≫ π) =
        pullback.fst Z.hom (g) ≫ pullback.fst V.hom π := by
      rw [← hs, ← Category.assoc]
      have hh : s.inv.left ≫ s.hom.left = 𝟙 _ := congrArg (fun z ↦ z.left) s.inv_hom_id
      rw [hh, Category.id_comp]
    simp only [lhs, rhs, etale_comp_left, Category.assoc]
    rw [reassoc_of% (smallEtaleBaseChange_map_left_fst π u.hom), hu, reassoc_of% hv]
    erw [← absolutePower_naturality p (pullback.fst V.hom π) hZ hV n, ← Category.assoc,
      hd, ht, hs']
  · simpa only [Category.assoc] using
      (smallEtaleBaseChange_fst_snd π (b₀) lhs).trans (smallEtaleBaseChange_fst_snd π (b₀) rhs).symm

variable (R : Type) [CommRing R]
local notation "M" => ModuleCat.{1} R
local instance geometricTwistModuleLimits : HasLimitsOfSize.{0,0} M := hasLimitsOfSizeOfUnivLE _

/-- For every arithmetic module sheaf, the isomorphism given by geometric
restriction and deck descent is exactly the adjoint of the base change
of the Stacks Frobenius descent. -/
theorem geometricFrobeniusTwist_eq (F : EtaleModules.{0,0} R Y) :
    (moduleRestrictionIso R (g) (a) (e)).hom.app _ ≫ (deckArithmeticIso π (a) (ha) (M)).hom.app F =
      ((etaleModuleInverseImageAdj R (g)).homEquiv _ _).symm
        ((etaleModuleBaseChangeTwist R π (g) (b₀) (w)
          (geometricFrobeniusPushforwardIso (Over.mk f) p n hcard (M)).hom).app F) := by
  let W := (etaleModuleInverseImage R π).obj F
  apply ((etaleModuleInverseImageAdj R (g)).homEquiv W W).eq_symm_apply.mpr
  rw [etaleModuleBaseChangeTwist_app]
  apply ((etaleModuleInverseImageAdj R π).homEquiv F _).eq_symm_apply.mpr
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  have hd := moduleArithmeticDescent_section R π (g) (a) (ha) (e) F V.unop
  have hs := baseChangeTwistAdj_section π (g) (b₀) (w) (i) R F V.unop
  rw [geometricFrobeniusTwist_siteMap sq p n hcard σ hσ] at hd
  exact hd.trans hs.symm

omit [CharP Ω p] in
/-- On the Stacks field base change the endomorphism used in the
cartesian description is its named geometric Frobenius. -/
theorem fieldBaseChangeGeometricFrobenius_eq (Yk : CategoryTheory.Over (Spec (.of k))) :
    geometricFrobeniusBaseChange Yk Ω p n hcard =
      baseChangedGeometricFrobenius (IsPullback.of_hasPullback Yk.hom (specAlgebraMap k Ω)) p n hcard := by
  apply pullback.hom_ext
  · exact (geometricFrobeniusBaseChange_comp_fst Yk Ω p n hcard).trans
      ((IsPullback.of_hasPullback Yk.hom (specAlgebraMap k Ω)).lift_fst _ _ _).symm
  · exact (geometricFrobeniusBaseChange_comp_snd Yk Ω p n hcard).trans
      ((IsPullback.of_hasPullback Yk.hom (specAlgebraMap k Ω)).lift_snd _ _ _).symm

end DimensionGrowth.EtaleSiteComparison
