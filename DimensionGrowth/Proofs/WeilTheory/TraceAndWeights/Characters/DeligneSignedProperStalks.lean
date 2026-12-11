/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneLocalizationFibreFiniteness
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneSignedTowerLocalization
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPhaseLevelFiniteness
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenCartesianBaseChange

/-! Proper-base-change finiteness at every precision on an arithmetic signed
phase chart, using its geometric affine chart and both localization branches. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.Deligne
open EndpointOrthogonality EtaleBaseChange EtaleCompactSections EtaleLinearHom BettiPhaseGraph KummerSign ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {k Ω A B : Type} [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω] [CommRing A] [Nontrivial A]
  [Algebra k A] [CommRing B] [Nontrivial B] [Algebra k B] [Algebra Ω B] [IsNoetherian (Spec (.of B))]
  {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f] (s : Spec (.of Ω) ⟶ Y) (O : X.Opens)
  (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] (h : A →+* B) (scalars : ∀ x, h (algebraMap k A x) = algebraMap k B x)
  (w : Spec (.of B) ⟶ pullback f s) [IsOpenImmersion w] (sq : IsPullback (Spec.map (CommRingCat.ofHom h)) w j (pullback.fst f s))
  [IsSeparated (w ≫ pullback.snd f s)] [LocallyOfFiniteType (w ≫ pullback.snd f s)] [QuasiCompact (w ≫ pullback.snd f s)]
  (r u : A) (et : Algebra.Etale A (Cover u)) (et' : Algebra.Etale B (Cover (h u))) (unit : IsUnit (h u)) (two : IsUnit (2 : Ω))
local notation "Λ" => Integral k
local notation "P" => Scheme.pointSmallEtale s
local notation "D" => signedTower (k:=k) r u et
local notation "D'" => signedTower (k:=k) (h r) (h u) et'

include scalars sq unit two et' in
theorem signedProperStalks_finite (a d : ℕ) :
    let F := (extensionByZero j (Λ)).obj ((D).obj (op a))
    Finite ((P).sheafFiber.obj ((relativeDegree f (Λ) d).obj (openLocalization O.ι F).X₁) : ModuleCat (Λ)) ∧
    Finite ((P).sheafFiber.obj ((relativeDegree f (Λ) d).obj F) : ModuleCat (Λ)) ∧
    Finite ((P).sheafFiber.obj ((relativeDegree f (Λ) d).obj (openLocalization O.ι F).X₃) : ModuleCat (Λ)) := by
  intro F
  let G := (D').obj (op a)
  have : (extensionByZero j (Λ)).Additive := (extensionByZeroAdjunction j).left_adjoint_additive
  have kill : 2^a • 𝟙 ((D).obj (op a)) = 0 := coefficientAnnihilator_map
    (tensorCoefficientRight (signSheaf u et (Λ))) (fourierIntegralLevelDiagram_annihilator (k:=k) r a)
  have killG : 2^a • 𝟙 G = 0 := coefficientAnnihilator_map
    (tensorCoefficientRight (signSheaf (h u) et' (Λ))) (fourierIntegralLevelDiagram_annihilator (k:=k) (h r) a)
  have : Finite (regularLevelModule k a) := finite_level k a
  have lc : G.IsLocallyConstantIn _ (fun E : ModuleCat.{0} (Λ) ↦ Finite E) :=
    (signedLevel_locallyConstant (k:=k) (h r) Ω two (h u) et' unit a).mono fun _ ⟨e⟩ ↦ Finite.of_injective _ e.toLinearEquiv.injective
  let c := (signedTower_baseChange h scalars r u (h r) (h u) rfl rfl et et').app (op a)
  let model := (extensionByZeroArithmeticIso sq (Λ)).app ((D).obj (op a)) ≪≫ (extensionByZero w (Λ)).mapIso c
  have cut : FourierFiniteCut (𝟭 (ModSheaf (Spec (.of B)) (Λ))) := ⟨∅, fun _ _ ↦ Or.inl (fun _ ↦ ⟨Iso.refl _⟩)⟩
  exact properLocalizationStalks_finite f O s F 2 a (coefficientAnnihilator_map (extensionByZero j (Λ)) kill)
    w (𝟭 _) cut G lc killG model d

end DimensionGrowth.Deligne
