/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksCharacterExcision
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneSignedCutFibreRanks
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricDerivedLinearNaturality

/-! On a descended signed tower the Stacks compact group on which canonical
Frobenius acts has the dimension of the geometric compact group of the cut. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open EtaleSiteComparison EtaleBaseChange EtaleCompactSections EtaleLinearHom BettiPhaseGraph
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable {V W : Scheme.{0}} (v : V ⟶ W) (R : Type) [CommRing R]
local notation "H" d:arg => Sheaf.functorH.{0,0} V.smallEtaleTopology d
local notation "PB" A:arg => arithmeticPullback v A

theorem realizationEquiv_apply (F : ModSheaf W R) (d : ℕ) (x : realizedModule ((PB AddCommGrpCat.{0}) ⋙ (H d)) F) :
    arithmeticRealizationEquiv v F d x = Sheaf.H.map.{0} ((arithmeticPullbackForget (R:=R) v).hom.app F) d x := rfl

theorem realizationEquiv_natural {F G : ModSheaf W R} (a : F ⟶ G) (d : ℕ)
    (x : realizedModule ((PB AddCommGrpCat.{0}) ⋙ (H d)) F) :
    arithmeticRealizationEquiv v G d (((realizedLinearFunctor R ((PB AddCommGrpCat.{0}) ⋙ (H d))).map a).hom x) =
      ((fourierModuleCohomologyFunctor V R d).map ((PB (ModuleCat.{0} R)).map a)).hom (arithmeticRealizationEquiv v F d x) := by
  rw [realizationEquiv_apply,realizationEquiv_apply]
  let ab := forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}
  let U := sheafCompose W.smallEtaleTopology ab
  let U' := sheafCompose V.smallEtaleTopology ab
  let e := arithmeticPullbackForget (R:=R) v
  change Sheaf.H.map.{0} (e.hom.app G) d (Sheaf.H.map.{0} ((U ⋙ (PB AddCommGrpCat.{0})).map a) d x) =
    Sheaf.H.map.{0} (((PB (ModuleCat.{0} R)) ⋙ U').map a) d (Sheaf.H.map.{0} (e.hom.app F) d x)
  rw [← Sheaf.H.map_comp_apply.{0},← Sheaf.H.map_comp_apply.{0},e.hom.naturality a]

def realizedArithmeticPullbackIso (d : ℕ) :
    realizedLinearFunctor R ((PB AddCommGrpCat.{0}) ⋙ (H d)) ≅
      (PB (ModuleCat.{0} R)) ⋙ fourierModuleCohomologyFunctor V R d :=
  NatIso.ofComponents (F:=realizedLinearFunctor R ((PB AddCommGrpCat.{0}) ⋙ (H d)))
    (G:=(PB (ModuleCat.{0} R)) ⋙ fourierModuleCohomologyFunctor V R d)
    (fun F ↦ (arithmeticRealizationEquiv v F d).toModuleIso)
    (fun a ↦ ModuleCat.hom_ext (LinearMap.ext (realizationEquiv_natural v R a d)))

variable {k K Ω A B : Type} [Field k] [Fintype k] [Field K] [Field Ω] [Algebra K Ω]
  [CommRing A] [Nontrivial A] [Algebra k A] [CommRing B] [Nontrivial B] [Algebra k B] [IsNoetherian (Spec (.of B))]
  (f : Spec (.of A) ⟶ Spec (.of K)) (J : CompactificationOf (Over.mk f))
  (h : A →+* B) (scalars : ∀ x, h (algebraMap k A x) = algebraMap k B x)
  (w : Spec (.of B) ⟶ fieldBaseChange (Over.mk J.toBase) Ω) [IsOpenImmersion w]
  (sq : IsPullback (Spec.map (CommRingCat.ofHom h)) w J.immersion (fieldBaseChangeProj (Over.mk J.toBase) Ω))
  (r u : A) (et : Algebra.Etale A (KummerSign.Cover u)) (et' : Algebra.Etale B (KummerSign.Cover (h u)))
  (L : ModSheaf (Spec (.of A)) (Integral k) ⥤ ModSheaf (Spec (.of A)) (Integral k))
  (L' : ModSheaf (Spec (.of B)) (Integral k) ⥤ ModSheaf (Spec (.of B)) (Integral k))
local notation "Λ" => Integral k
local notation "D" => signedTower (k:=k) r u et
local notation "E" => signedTower (k:=k) (h r) (h u) et'
local notation "π" => fieldBaseChangeProj (Over.mk J.toBase) Ω
local notation "ιM" => ModuleCat.uliftFunctor.{1,0} (Λ)
local notation "lift" => sheafCompose (Spec (.of A)).smallEtaleTopology (ιM)
local notation "Hc" d:arg => compactSupportSheafCohomology (Λ) f J Ω (d : ℤ)
local notation "pull" => arithmeticPullback (Spec.map (CommRingCat.ofHom h)) (ModuleCat.{0} (Λ))

include sq scalars in
def stacksSignedCutFibreTower (cmp : L ⋙ (pull) ≅ (pull) ⋙ L') (d : ℕ) :
    ((D) ⋙ L ⋙ (lift)) ⋙ (Hc d) ≅ ((E) ⋙ L' ⋙ fourierCompactModuleFunctor w (Λ) d) ⋙ (ιM) := by
  let a := Functor.isoWhiskerLeft ((D) ⋙ L) (geometricCompactDerivedLinearIso (Λ) Ω f J d).symm
  let b := Functor.isoWhiskerRight (Functor.isoWhiskerLeft ((D) ⋙ L ⋙ extensionByZero J.immersion (Λ))
    (realizedArithmeticPullbackIso (π) (Λ) d)) (ιM)
  let q := Functor.isoWhiskerLeft ((D) ⋙ L) (extensionByZeroArithmeticIso sq (Λ))
  let v := Functor.isoWhiskerRight (Functor.isoWhiskerLeft (D) cmp) (extensionByZero w (Λ))
  let e := Functor.isoWhiskerRight (signedTower_baseChange h scalars r u (h r) (h u) rfl rfl et et') (L' ⋙ extensionByZero w (Λ))
  exact a ≪≫ b ≪≫ Functor.isoWhiskerRight (q ≪≫ v ≪≫ e)
    (fourierModuleCohomologyFunctor _ (Λ) d ⋙ (ιM))

include sq scalars in
theorem stacksSignedCutFrobenius_finrank (cmp : L ⋙ (pull) ≅ (pull) ⋙ L') (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    Module.finrank Coeff ((stacksCharacterLimit ι ψ).obj (((D) ⋙ L ⋙ (lift)) ⋙ (Hc d))) =
      Module.finrank Coeff ((ModuleCat.extendScalars (specialize k ι ψ)).obj (limit ((E) ⋙ L' ⋙ fourierCompactModuleFunctor w (Λ) d))) := by
  let e := stacksSignedCutFibreTower f J h scalars w sq r u et et' L L' cmp d
  let T := (E) ⋙ L' ⋙ fourierCompactModuleFunctor w (Λ) d
  let v := lim.mapIso e ≪≫ (preservesLimitIso (ιM) T).symm
  let ρ := ModuleCat.extendScalars.{0,0,1} (specialize k ι ψ)
  let := (specialize k ι ψ).toAlgebra
  let a := (ULift.moduleEquiv (R:=Λ) (M:=(limit T : ModuleCat.{0} (Λ)))).baseChange (Λ) Coeff _ _
  exact ((ρ.mapIso v).toLinearEquiv.finrank_eq).trans a.finrank_eq

end DimensionGrowth.Deligne
