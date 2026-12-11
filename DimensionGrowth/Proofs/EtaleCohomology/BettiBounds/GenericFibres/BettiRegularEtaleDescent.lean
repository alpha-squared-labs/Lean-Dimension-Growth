/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiEtaleCoverDetection
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityRegularTowerDoubleLift

/-! Recover a single isomorphism of two dyadic sheaf towers on the
original base. One surjective étale cover on which the reference tower
is regular suffices to control its automorphisms. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom EndpointOrthogonality ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    {X Y : Scheme.{0}} (p : Y ⟶ X) [Etale p] [Surjective p] (r : A) (w : Y ⟶ Spec (.of A))
local notation "Λ" => Integral k
local notation "pb" f:arg => arithmeticPullback f (ModuleCat.{0} (Λ))
local notation "D" => fourierIntegralLevelDiagram (k := k) r
variable (G : ℕᵒᵖ ⥤ ModSheaf X (Integral k))
    (split : G ⋙ arithmeticPullback p (ModuleCat.{0} (Integral k)) ≅
      fourierIntegralLevelDiagram (k := k) r ⋙ arithmeticPullback w (ModuleCat.{0} (Integral k)))
local notation "red" F:arg n:arg => (F : ℕᵒᵖ ⥤ ModSheaf X (Λ)).map (homOfLE (Nat.le_succ n)).op

include split in
private theorem regularOnBase (n : ℕ) : HasRegularStalks (k := k) n (G.obj (op n)) := by
  intro x
  obtain ⟨t,fac⟩ := liftThroughEtaleCover p (geometricPoint x)
  let F := G.obj (op n)
  exact ⟨(pointStalkOfEq fac F).symm ≪≫ ((arithmeticPullbackStalk p (ModuleCat.{0} (Λ)) t).app F).symm ≪≫
    (Scheme.pointSmallEtale t).sheafFiber.mapIso (split.app (op n)) ≪≫
    (arithmeticPullbackStalk w (ModuleCat.{0} (Λ)) t).app _ ≪≫ ((bettiRegularPhaseStalk (k := k) r (t ≫ w)).app (op n)).symm⟩

private theorem regularEpi (F : ℕᵒᵖ ⥤ ModSheaf X (Λ)) (n : ℕ)
    (reg : ∀ a, HasRegularStalks (k := k) a (F.obj (op a)))
    (lift : ∃ s, red F n ≫ s = (2 : ℕ) • 𝟙 _) : Epi (red F n) := by
  apply (geometricStalks_conservative.jointlyReflectEpimorphisms.epi_iff _).mpr
  intro x
  let E := geometricStalks X (Λ) x
  have : E.Additive := E.additive_of_preserves_binary_products
  exact regularReduction_epi_of_doubleLift _ E n lift (reg (n+1) x).some (reg n x).some

/-- Levelwise comparison of additive realizations of the dyadic
reductions upgrades to a tower comparison downstairs. -/
@[no_expose] def regularTowerIso_of_etaleCover [IsNoetherian Y]
    (F : ℕᵒᵖ ⥤ ModSheaf X (Λ)) (levels : ∀ n, Nonempty (F.obj (op n) ≅ G.obj (op n)))
    (left : ∀ n, ∃ s, red F n ≫ s = (2 : ℕ) • 𝟙 _)
    (right : ∀ n, ∃ s, red G n ≫ s = (2 : ℕ) • 𝟙 _) : F ≅ G := by
  let regG := regularOnBase p r w G split
  have regF (n) : HasRegularStalks (k := k) n (F.obj (op n)) := fun x ↦
    ⟨(geometricStalks _ _ x).mapIso (levels n).some ≪≫ (regG n x).some⟩
  apply scalarQuotientTowerIso F G (fun n ↦ 2^n)
  · intro n
    have := regularEpi F n regF (left n)
    exact regularSheaf_scalarQuotient _ n (regF _) (regF _)
  · intro n
    have := regularEpi G n regG (right n)
    exact regularSheaf_scalarQuotient _ n (regG _) (regG _)
  · intro n
    let e := split.app (op n)
    let a := (levels n).some
    let H := pb p
    have : H.Faithful := etaleCover_faithful p (Λ)
    let B := ((D) ⋙ pb w).obj (op n)
    have : Finite (B ⟶ B) := regularPullback_finiteEnd r w n
    apply Finite.of_injective (fun i : F.obj (op n) ≅ G.obj (op n) ↦
      e.inv ≫ H.map (a.inv ≫ i.hom) ≫ e.hom)
    intro i j eq
    apply Iso.ext
    apply (cancel_epi a.inv).mp
    apply H.map_injective
    apply (cancel_mono e.hom).mp
    exact (cancel_epi e.inv).mp eq
  · exact levels

end DimensionGrowth.BettiPhaseGraph
