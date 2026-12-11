/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FunctionFields.FourierSeparableCurveBound
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MayerVietorisAbsolute

/-! The absolute two-open Mayer–Vietoris sequence (Stacks Project, 0A50)
for the bounded-exponent coefficients used on geometric fibres. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth
open EtaleCompactSections
open scoped EtaleCompactSections.BoundaryCoefficients
open Stacks.EtaleCohomology.MayerVietoris
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "Ab" => AddCommGrpCat.{1}
local notation "J" Z:arg => topology Z
local notation "K" Z:arg => Scheme.smallEtaleTopology Z
local notation "dn" Z:arg => (AsSmall.down : Site Z ⥤ Scheme.Etale Z)
local notation "E" Z:arg => Functor.IsDenseSubsite.sheafEquiv (J Z) (K Z) (dn Z) Ab

/-- The one-universe model used for Mayer–Vietoris computes the cohomology on the original site. -/
def fourierMayerVietoris_siteComparison (Z : Scheme.{0}) (F : Sheaf (K Z) Ab) (q : ℕ) :
    Sheaf.H.{1} ((E Z).inverse.obj F) q ≃+ Sheaf.H.{1} F q := by
  let e := E Z
  have : e.symm.functor.Additive := ⟨rfl⟩
  have : e.inverse.Additive := ‹e.symm.functor.Additive›
  have : e.functor.Additive := Equivalence.inverse_additive e.symm
  let A := AddCommGrpCat.of (ULift.{1} ℤ)
  let c := (equivCommuteConstant (J Z) Ab (K Z) (dn Z) (selfIsTerminal Z)
    ((selfIsTerminal Z).isTerminalObj (dn Z) _)).app A
  exact (e.toAdjunction.extEquiv (X := (constantSheaf (J Z) Ab).obj A) (Y := F) (n := q)).symm.trans
    ((((Abelian.extFunctor.{1} q).mapIso c.op).app F).symm.addCommGroupIsoToAddEquiv)

theorem fourierMayerVietoris_modelVanishing (Z : Scheme.{0}) {m d : ℕ} (bound : FourierAnnihilatorBound Z m d)
    (F : Sheaf (J Z) Ab) (ann : m • 𝟙 F = 0) (q : ℕ) (high : d < q) : Subsingleton (Sheaf.H.{1} F q) := by
  let e := E Z
  have : e.symm.functor.Additive := ⟨rfl⟩
  have : e.inverse.Additive := ‹e.symm.functor.Additive›
  have : e.functor.Additive := Equivalence.inverse_additive e.symm
  have h := bound (e.functor.obj F) (coefficientAnnihilator_map e.functor ann) q high
  let i := (Sheaf.functorH.{1,1,1,1} (J Z) q).mapIso (e.unitIso.app F)
  exact (i.addCommGroupIsoToAddEquiv.trans (fourierMayerVietoris_siteComparison Z _ q)).injective.subsingleton

set_option maxHeartbeats 550000 in
/-- Two opens raise the larger bound on the charts and the intersection by at most one. -/
theorem fourierMayerVietoris_binaryBound (Z : Scheme.{0}) (U V : Z.Opens) (cover : U ⊔ V = ⊤)
    (m d : ℕ) (hu : FourierAnnihilatorBound U.toScheme m d) (hv : FourierAnnihilatorBound V.toScheme m d)
    (hw : FourierAnnihilatorBound (U ⊓ V).toScheme m d) : FourierAnnihilatorBound Z m (d+1) := by
  intro F ann q high
  let e := E Z
  have : e.symm.functor.Additive := ⟨rfl⟩
  have : e.inverse.Additive := ‹e.symm.functor.Additive›
  let G := e.inverse.obj F
  have kill := coefficientAnnihilator_map e.inverse ann
  obtain ⟨r,rfl⟩ : ∃ r, q = r+1 := ⟨q-1,by omega⟩
  have h (W : Z.Opens) (bound : FourierAnnihilatorBound W.toScheme m d) (n : ℕ) (hn : d < n) :
      Subsingleton (Sheaf.H.{1} ((opensRestriction Z W).obj G) n) := by
    let P := opensRestriction Z W
    have : P.Additive := ⟨rfl⟩
    exact fourierMayerVietoris_modelVanishing W.toScheme bound _ (coefficientAnnihilator_map P kill) n hn
  have w₁ := h (U ⊓ V) hw r (by omega)
  have u₁ := h U hu (r+1) (by omega)
  have v₁ := h V hv (r+1) (by omega)
  have S := coverSequence_exact G U V cover r (r+1) rfl
  have ex := S.exact 2
  have left : IsZero (S.sc 2).X₁ := AddCommGrpCat.isZero_of_subsingleton (G := AddCommGrpCat.of (Sheaf.H.{1} ((opensRestriction Z (U ⊓ V)).obj G) r))
  have right : IsZero (S.sc 2).X₃ := (biprod_isZero_iff _ _).mpr ⟨AddCommGrpCat.isZero_of_subsingleton _, AddCommGrpCat.isZero_of_subsingleton _⟩
  have hinj : Function.Injective (S.sc 2).g.hom :=
    (AddCommGrpCat.mono_iff_injective _).mp ((ShortComplex.exact_iff_mono _ (left.eq_of_src _ _)).mp ex)
  have hs := AddCommGrpCat.subsingleton_of_isZero right
  have : Subsingleton (Sheaf.H.{1} G (r+1)) := ⟨fun a b ↦ hinj (hs.elim _ _)⟩
  exact (fourierMayerVietoris_siteComparison Z F (r+1)).symm.injective.subsingleton
end DimensionGrowth
