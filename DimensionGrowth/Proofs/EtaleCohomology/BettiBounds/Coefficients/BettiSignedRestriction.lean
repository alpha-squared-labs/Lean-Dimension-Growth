/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerCoverTrivialization
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiRegularEtaleDescent

/-! Coherence of the signed tower after the original additive cut on a
retained open. Descent uses the actual cover where the sign line is trivial. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry Opposite
namespace DimensionGrowth.BettiPhaseGraph
open EndpointOrthogonality KummerSign EtaleCompactSections EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (r u : A) (et : Algebra.Etale A (Cover u))
local notation "Λ" => Integral k
local notation "M" => ModuleCat.{0} (Λ)
local notation "X" => Spec (.of A)
local notation "D" => fourierIntegralLevelDiagram (k := k) r
local notation "T" => signedTower (k := k) r u et
local notation "red" n:arg => (homOfLE (Nat.le_succ n)).op

private theorem signedReduction_doubleLift (n : ℕ) : ∃ s, (T).map (red n) ≫ s = (2 : ℕ) • 𝟙 _ := by
  let L := signSheaf u et (Λ)
  let H := tensorCoefficientRight L
  obtain ⟨l,hl⟩ := phaseLevel_doubleLift (k := k) r n
  refine ⟨H.map l,?_⟩
  change H.map ((D).map (red n)) ≫ H.map l = _
  rw [← H.map_comp,hl,H.map_nsmul,H.map_id]
  rfl

variable (K : Type) [Field K] [IsAlgClosed K] [Algebra K A] (two : IsUnit (2 : K)) (hu : IsUnit u)
    {Y : Scheme.{0}} [IsNoetherian Y] (w : Y ⟶ Spec (.of A))
    (cut : AffineModules A (Integral k) ⥤ AffineModules A (Integral k)) [cut.Additive]
    (inside : ∀ F, Nonempty ((arithmeticPullback w (ModuleCat.{0} (Integral k))).obj (cut.obj F) ≅
      (arithmeticPullback w (ModuleCat.{0} (Integral k))).obj F))

/-- Objectwise retention on the open suffices for the full original
signed dyadic tower, even when neither cut was chosen functorially in
the presentation of the geometric domain. -/
@[no_expose] def signedCut_restrictionTower :
    ((T) ⋙ cut) ⋙ arithmeticPullback w (M) ≅ (T) ⋙ arithmeticPullback w (M) := by
  let V := siteObject u et
  let π := V.hom
  have twoA : IsUnit (2 : A) := by simpa only [map_ofNat] using two.map (algebraMap K A)
  let b := (cover_finiteEtale u hu twoA).2.some
  letI : Nontrivial (Cover u) := b.repr.toEquiv.nontrivial
  letI : Module.Free A (Cover u) := Module.Free.of_basis b
  letI : Module.Finite A (Cover u) := Module.Finite.of_basis b
  have : Surjective π := ⟨Algebra.IsIntegral.comap_surjective A (Cover u)⟩
  have : IsFinite π := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let f := pullback.fst w π
  let g := pullback.snd w π
  have : IsLocallyNoetherian Y := IsNoetherian.toIsLocallyNoetherian
  have : IsNoetherian (pullback w π) := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  let pb {Z W : Scheme.{0}} (a : Z ⟶ W) := arithmeticPullback a (M)
  let sq := arithmeticPullbackSquare (M) w π f g pullback.condition
  let G := (T) ⋙ pb w
  let e : G ⋙ pb f ≅ (D) ⋙ pb (g ≫ π) := Functor.isoWhiskerLeft (T) sq ≪≫
    Functor.isoWhiskerRight (signedTower_onCover K two u et hu r) (pb g) ≪≫
    Functor.isoWhiskerLeft (D) (arithmeticPullbackComp (M) g π).symm
  have : (pb w).Additive := (pb w).additive_of_preserves_binary_products
  apply regularTowerIso_of_etaleCover f r (g ≫ π) G e _ (fun n ↦ inside ((T).obj (op n)))
  · intro n
    obtain ⟨l,eq⟩ := signedReduction_doubleLift (k := k) r u et n
    let H := cut ⋙ pb w
    refine ⟨H.map l,?_⟩
    change H.map _ ≫ H.map l = _
    rw [← H.map_comp,eq,H.map_nsmul,H.map_id]
    rfl
  · intro n
    obtain ⟨l,eq⟩ := signedReduction_doubleLift (k := k) r u et n
    refine ⟨(pb w).map l,?_⟩
    change (pb w).map _ ≫ (pb w).map l = _
    rw [← (pb w).map_comp,eq,(pb w).map_nsmul,(pb w).map_id]
    rfl

end DimensionGrowth.BettiPhaseGraph
