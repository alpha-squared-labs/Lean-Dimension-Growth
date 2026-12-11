/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierPolynomialTower
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierElimination

/-! Pullbacks and coefficients used in successive affine equation sections. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Polynomial
open Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {L : Type} [Field L] {P S A : CommAlgCat.{0} L}
abbrev multiplierSpec {V W : CommAlgCat.{0} L} (f : V →ₐ[L] W) : Spec (.of W) ⟶ Spec (.of V) :=
  Spec.map (CommRingCat.ofHom f.toRingHom)

theorem multiplierSpec_comp (f : S →ₐ[L] A) (v : P →ₐ[L] S) :
    multiplierSpec (f.comp v) = multiplierSpec f ≫ multiplierSpec v :=
  Spec.map_comp (CommRingCat.ofHom v.toRingHom) (CommRingCat.ofHom f.toRingHom)

theorem multiplierLine_finiteType (A : Type) [CommRing A] :
    LocallyOfFiniteType (Spec.algebraMap A (Polynomial A)) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem multiplierGroundSpec_finiteType (r : ℕ) (S : CommAlgCat.{0} L) :
    LocallyOfFiniteType (multiplierSpec (multiplierGround S r)) := by
  induction r with
  | zero =>
    change LocallyOfFiniteType (Spec.map (𝟙 (CommRingCat.of S)))
    rw [Spec.map_id]; infer_instance
  | succ r ih =>
    rw [multiplierGround, multiplierSpec_comp]
    have : LocallyOfFiniteType (Spec.algebraMap (multiplierRing S r) (Polynomial (multiplierRing S r))) :=
      multiplierLine_finiteType _
    exact MorphismProperty.comp_mem (@LocallyOfFiniteType) _ _ this ih

theorem multiplierSection_square (r : ℕ) (f : S →ₐ[L] A) (v : P →ₐ[L] S) :
    multiplierSpec (multiplierRingMap f r) ≫ multiplierSpec ((multiplierGround S r).comp v) =
      multiplierSpec ((multiplierGround A r).comp (f.comp v)) := by
  rw [← multiplierSpec_comp]
  apply congrArg multiplierSpec
  ext x
  exact multiplierRingMap_ground f r (v x)

variable (R : Type) [CommRing R]
local notation "Mod" A:arg => EtaleModules.{0,0} R (Spec (.of A))
local notation "pb" f:arg => etaleModuleInverseImage.{0,0} R f

/-- Write the total phase as the single multiplier expression at the level
of ring maps, before applying inverse image on the étale site. -/
theorem multiplierPhase_succ_map (r : ℕ) (a : Fin (r+1) → S) (b : S) :
    multiplierConstantMap (F := L) (multiplierLinearPhase (r+1) a b) =
      multiplierPhaseMap (F := L) (multiplierGround S r (a 0)) (multiplierLinearPhase r (fun i ↦ a i.succ) b) := by
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  rfl

theorem multiplierGround_succ_projection (r : ℕ) (v : P →ₐ[L] S) :
    multiplierSpec ((multiplierGround S (r+1)).comp v) =
      Spec.algebraMap (multiplierRing S r) (Polynomial (multiplierRing S r)) ≫
        multiplierSpec ((multiplierGround S r).comp v) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  rfl

/-- The coefficient of the affine-space integral before one elimination.
All equality transports take place on scheme morphisms. -/
def multiplierStepInput (r : ℕ) (v : P →ₐ[L] S) (a : Fin (r+1) → S) (b : S) (G : Mod P) (N : Mod (Polynomial L)) :
    (pb (multiplierSpec ((multiplierGround S (r+1)).comp v))).obj G ⊗
      (pb (multiplierConstantMap (F := L) (multiplierLinearPhase (r+1) a b))).obj N ≅
    multiplierIntegrand R (multiplierGround S r (a 0)) (multiplierLinearPhase r (fun i ↦ a i.succ) b)
      ((pb (multiplierSpec ((multiplierGround S r).comp v))).obj G) N :=
  (eqToIso (congrArg (fun h ↦ (pb h).obj G) (multiplierGround_succ_projection r v)) ≪≫
    (etaleModuleInverseImageCompIso R _ _).app G) ⊗ᵢ
    eqToIso (congrArg (fun h ↦ (pb h).obj N) (multiplierPhase_succ_map r a b))

/-- Transport the chosen coefficients (and their degree) between
compactifications of the same morphism. -/
def multiplierTransport {X Y : Scheme.{0}} [CompactSpace Y] [QuasiSeparatedSpace Y]
    {p q : X ⟶ Y} (h : p = q) [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    (jp : CompactificationOf (Over.mk p)) (jq : CompactificationOf (Over.mk q))
    [Finite R] {M N : EtaleModules.{0,0} R X} (e : M ≅ N) (d : ℤ) :
    (derivedLowerShriek.{0,0} p jp R).obj ((DerivedCategory.Plus.singleFunctor _ d).obj M) ≅
    (derivedLowerShriek.{0,0} q jq R).obj ((DerivedCategory.Plus.singleFunctor _ d).obj N) := by
  subst q
  exact (derivedLowerShriekCompactificationIso p jp jq R).app ⟨_, isTorsionPlus_of_finite R _ _⟩ ≪≫
    (derivedLowerShriek.{0,0} p jq R).mapIso ((DerivedCategory.Plus.singleFunctor _ d).mapIso e)

/-- After imposing the first equation, both the old coefficient and the new
line factor are pulled from the same original base. -/
def multiplierSectionCoefficient (f : S →ₐ[L] A) (v : P →ₐ[L] S) (r : ℕ)
    (T : Mod L) (G : Mod P) (N : Mod (Polynomial L)) (a : Fin r → S) (b : S) :
    (pb (Spec.algebraMap L (multiplierRing A r))).obj T ⊗
      ((pb (multiplierSpec (multiplierRingMap f r))).obj
        ((pb (multiplierSpec ((multiplierGround S r).comp v))).obj G) ⊗
        (pb (multiplierConstantMap (F := L) (multiplierRingMap f r (multiplierLinearPhase r a b)))).obj N) ≅
    (pb (multiplierSpec ((multiplierGround A r).comp (f.comp v)))).obj ((pb (Spec.algebraMap L P)).obj T ⊗ G) ⊗
      (pb (multiplierConstantMap (F := L) (multiplierLinearPhase r (fun i ↦ f (a i)) (f b)))).obj N := by
  let u := multiplierSpec ((multiplierGround A r).comp (f.comp v))
  have triangle : u ≫ Spec.algebraMap L P = Spec.algebraMap L (multiplierRing A r) := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun x ↦ ((multiplierGround A r).comp (f.comp v)).commutes x)
  let top : (pb (Spec.algebraMap L (multiplierRing A r))).obj T ≅ (pb u).obj ((pb (Spec.algebraMap L P)).obj T) :=
    eqToIso (by rw [← triangle]) ≪≫ (etaleModuleInverseImageCompIso R u (Spec.algebraMap L P)).app T
  let coeff := ((etaleModuleInverseImageCompIso R (multiplierSpec (multiplierRingMap f r))
    (multiplierSpec ((multiplierGround S r).comp v))).app G).symm ≪≫
      eqToIso (show _ = (pb u).obj G by rw [multiplierSection_square])
  rw [multiplierRingMap_phase]
  exact (α_ _ _ _).symm ≪≫ (((top ⊗ᵢ coeff) ≪≫ Functor.Monoidal.μIso (pb u) _ _) ⊗ᵢ Iso.refl _)

end DimensionGrowth.BettiPhaseGraph
