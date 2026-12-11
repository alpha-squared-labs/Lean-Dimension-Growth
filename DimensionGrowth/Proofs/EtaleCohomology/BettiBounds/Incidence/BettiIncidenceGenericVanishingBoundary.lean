/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceGenericVanishingPoint
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceGenericVanishingCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericAffineExcisionFibre

/-! The actual module on a specialized hyperplane complement gives the
spatial extension by zero whose ordinary direct image has zero boundary. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology

namespace DimensionGrowth.BettiIncidenceBaseChange

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- Forgetting the scalar action on a pulled-back finite coefficient sheaf. -/
def forgottenSpatialInverseImageIso (Λ : Type) [CommRing Λ] {V U : Scheme}
    (t : V ⟶ U) (M : EtaleModules.{0,0} Λ U) :
    (etaleModuleForgetAb.{0,0} Λ V).obj ((etaleModuleInverseImage.{0,0} Λ t).obj M) ≅
    (smallEtalePullbackAb t).obj ((etaleModuleForgetAb.{0,0} Λ U).obj M) :=
  ((etaleModuleForgetInverseImageIso.{0,0} Λ t).app M).symm ≪≫ ((smallEtalePullbackAbIsoEtaleAbelianInverseImage t).app _).symm

/-- The extension by zero from an arbitrary spatial open in the hyperplane
complement is the pullback of the universal spatial coefficient. -/
def spatialFiberModuleExtensionIso {W V V' U S A P P' : Scheme}
    (j : U ⟶ S) [IsOpenImmersion j] (p : P ⟶ S) (c : A ⟶ P)
    (d : P' ⟶ P) (h : W ⟶ P') (v : W ⟶ A) (square : h ≫ d = v ≫ c)
    (e : V' ⟶ V) (s : V' ⟶ W) [IsOpenImmersion s] (x : V ⟶ U) (y : V' ⟶ U) (xy : e ≫ x = y)
    (openSq : IsPullback y s j (h ≫ d ≫ p)) (Λ : Type) [CommRing Λ] (L : EtaleModules.{0,0} Λ V)
    (F : Sheaf U.smallEtaleTopology Ab.{1})
    (coef : (etaleModuleForgetAb.{0,0} Λ V).obj L ≅ (smallEtalePullbackAb x).obj F) :
    (extensionByZero.{0,0} s).obj ((etaleModuleForgetAb.{0,0} Λ V').obj
        ((etaleModuleInverseImage.{0,0} Λ e).obj L)) ≅
      (smallEtalePullbackAb v).obj ((smallEtalePullbackAb (c ≫ p)).obj ((extensionByZero.{0,0} j).obj F)) := by
  let E := (extensionByZero.{0,0} j).obj F
  let α := forgottenSpatialInverseImageIso Λ e L ≪≫ (smallEtalePullbackAb e).mapIso coef ≪≫
    (smallEtalePullbackAbCompIso e x).app F ≪≫ eqToIso (congrArg (fun z => (smallEtalePullbackAb z).obj F) xy)
  have w : h ≫ d ≫ p = v ≫ c ≫ p := by rw [← Category.assoc, square, Category.assoc]
  exact (extensionByZero.{0,0} s).mapIso α ≪≫ spatialExtension_cartesianIso y s j _ openSq F ≪≫
    eqToIso (congrArg (fun z => (smallEtalePullbackAb z).obj E) w) ≪≫ ((smallEtalePullbackAbCompIso v (c ≫ p)).app E).symm

/-- A universal boundary test passes to the ordinary direct image on the
chosen geometric generic fibre, with the closed complement and original
coefficient sheaf given on the actual spatial open. -/
theorem spatialFiberModule_higherBoundaryZero {D W A P S U X' P' V V' Z : Scheme}
    (j : U ⟶ S) [IsOpenImmersion j] (p : P ⟶ S) (c : A ⟶ P) [QuasiCompact c] [QuasiSeparated c]
    (τ : P ⟶ D) [IsAffine D] [IsIntegral D] (K : Type) [Field K] [Algebra D.functionField K]
    [Algebra.IsAlgebraic D.functionField K]
    {d : P' ⟶ P} {d₀ : P' ⟶ Spec (.of K)} (base : IsPullback d d₀ τ (genericParameterMap D K))
    {h : W ⟶ P'} {v : W ⟶ A} (hyper : IsPullback h v d c)
    {e : V' ⟶ V} {s : V' ⟶ W} [IsOpenImmersion s] {b : V' ⟶ X'} {j' : X' ⟶ P'}
    (corner : IsPullback b s j' h) {χ : X' ⟶ U} (sp : IsPullback χ j' j (d ≫ p))
    (i : Z ⟶ P') (ranges : Set.range j'.base = (Set.range i.base)ᶜ)
    (x : V ⟶ U) (xy : e ≫ x = b ≫ χ) (Λ : Type) [CommRing Λ] (L : EtaleModules.{0,0} Λ V)
    (F : Sheaf U.smallEtaleTopology Ab.{1})
    (coef : (etaleModuleForgetAb.{0,0} Λ V).obj L ≅ (smallEtalePullbackAb x).obj F)
    (q : ℕ)
    (univ : let E := (extensionByZero.{0,0} j).obj F
      IsZero ((smallEtalePullbackAb ((i ≫ d) ≫ p)).obj E) →
      IsZero ((smallEtalePullbackAb (i ≫ d)).obj (((smallEtalePushforwardAb c).rightDerived q).obj
        ((smallEtalePullbackAb (c ≫ p)).obj E)))) :
    IsZero ((smallEtalePullbackAb i).obj (((smallEtalePushforwardAb h).rightDerived q).obj
      ((extensionByZero.{0,0} s).obj ((etaleModuleForgetAb.{0,0} Λ V').obj ((etaleModuleInverseImage.{0,0} Λ e).obj L))))) := by
  let E := (extensionByZero.{0,0} j).obj F
  let G := (smallEtalePullbackAb (c ≫ p)).obj E
  have hd : Disjoint (Set.range (((i ≫ d) ≫ p).base)) (Set.range j.base) := by
    rw [Category.assoc]
    exact spatialComplement_disjoint χ j' j (d ≫ p) sp i ranges
  have z : IsZero ((smallEtalePullbackAb ((i ≫ d) ≫ p)).obj E) :=
    (isZero_etaleAbelianInverseImage_extensionByZero_of_disjoint.{0,0} _ j hd F).of_iso
      ((smallEtalePullbackAbIsoEtaleAbelianInverseImage _).app E)
  have bce := algebraicGenericExchange_onCartesian c τ K base hyper G q
  have hz := spatialBoundaryZero_baseChange c (i ≫ d) d h v hyper.w i (𝟙 _) (by rw [Category.id_comp]) G q bce (univ z)
  let α := spatialFiberModuleExtensionIso j p c d h v hyper.w e s x (b ≫ χ) xy
    (corner.paste_horiz sp) Λ L F coef
  exact hz.of_iso ((smallEtalePullbackAb i).mapIso (((smallEtalePushforwardAb h).rightDerived q).mapIso α))

end DimensionGrowth.BettiIncidenceBaseChange
