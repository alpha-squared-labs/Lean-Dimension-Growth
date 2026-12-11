/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteOpenSupport
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFiniteSheafMorphisms

/-! A surjective étale cover detects morphisms of module sheaves. After
such a cover trivializes the quadratic factor, the regular additive levels
have finite endomorphism sets over any Noetherian base. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom EndpointOrthogonality ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (p : Y ⟶ X) [Etale p] [Surjective p]

theorem liftThroughEtaleCover {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    ∃ t : Spec (.of Ω) ⟶ Y, t ≫ p = s := by
  let V : X.Etale := Scheme.Etale.mk p
  obtain ⟨y,hy⟩ := p.surjective (s default)
  obtain ⟨l,_⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective s rfl V ⟨y,hy⟩
  exact ⟨l.left,l.w⟩

theorem etaleCover_faithful (R : Type) [CommRing R] :
    (arithmeticPullback p (ModuleCat.{0} R)).Faithful := by
  constructor
  intro A B f g eq
  apply (geometricStalks_conservative (X := X) (R := R)).jointlyFaithful.map_injective
  intro x
  obtain ⟨t,fac⟩ := liftThroughEtaleCover p (geometricPoint x)
  let e := arithmeticPullbackStalk p (ModuleCat.{0} R) t ≪≫
    eqToIso (congrArg (fun s ↦ (Scheme.pointSmallEtale s).sheafFiber (A := ModuleCat.{0} R)) fac)
  exact (NatIso.naturality_1 e f).symm.trans (by
    change (e.inv.app A ≫ ((Scheme.pointSmallEtale t).sheafFiber.map _) ≫ e.hom.app B) = _
    rw [eq]
    exact NatIso.naturality_1 e g)

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (r : A) (w : Y ⟶ Spec (.of A))
local notation "Λ" => Integral k
local notation "reg" => fourierIntegralLevelDiagram (k := k) r ⋙ arithmeticPullback w (ModuleCat.{0} (Λ))

/-- Finite endomorphism sets of the actual pulled-back additive coefficient
at an individual precision. -/
theorem regularPullback_finiteEnd [IsNoetherian Y] (n : ℕ) :
    Finite ((reg).obj (op n) ⟶ (reg).obj (op n)) := by
  let F := (reg).obj (op n)
  let h := modPow k n
  let L := levelSheaf r (finiteEtale_fibre k A r).1 n
  let G := (arithmeticPullback w (ModuleCat.{0} (Level k n))).obj L
  let e : F ≅ (restrictCoeff Y h).obj G := (pullbackRestrictCoefficients w h).app L
  have : Finite ↑(regularLevelModule k n) := finite_level k n
  let coords (x : Y) : (geometricStalks Y (Λ) x).obj F ≅ regularLevelModule k n :=
    (arithmeticPullbackStalk w (ModuleCat.{0} (Λ)) (geometricPoint x)).app _ ≪≫
      ((bettiRegularPhaseStalk (k := k) r (geometricPoint x ≫ w)).app (op n)).symm
  let st (x : Y) := geometricStalks Y (Λ) x
  have : Finite (F ⟶ (restrictCoeff Y h).obj G) := finiteHom_toRestrictedLocalSystem h F G
    (arithmeticPullback_locallyConstant _ w L (characterSheaf_isLocallyLine r (finiteEtale_fibre k A r).1 _))
    (fun x ↦ Finite.of_equiv _ (coords x.val).symm.toLinearEquiv.toEquiv)
    (fun x ↦ Finite.of_equiv _ (((st x.val).mapIso e.symm) ≪≫ coords x.val).symm.toLinearEquiv.toEquiv)
  exact Finite.of_injective (fun f : F ⟶ F ↦ f ≫ e.hom) (fun _ _ ↦ (cancel_mono e.hom).mp)

end DimensionGrowth.BettiPhaseGraph
