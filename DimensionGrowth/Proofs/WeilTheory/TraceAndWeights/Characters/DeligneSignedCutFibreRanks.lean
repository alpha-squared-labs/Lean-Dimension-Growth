/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneFibreSectionsComparison
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneSignedProperStalks
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneChartSelectorBaseChange

/-! Degreewise agreement of the arithmetic Frobenius space and the geometric
compact rank for the same signed coefficient and the same descended cut. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.Deligne
open EndpointOrthogonality EtaleBaseChange EtaleCompactSections EtaleLinearHom BettiPhaseGraph KummerSign EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {k K Ω A B : Type} [Field k] [Fintype k] [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
  [CommRing A] [Nontrivial A] [Algebra k A] [CommRing B] [Nontrivial B] [Algebra k B] [IsNoetherian (Spec (.of B))]
  {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f] (c : Spec (.of K) ⟶ Y) (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
  (h : A →+* B) (scalars : ∀ x, h (algebraMap k A x) = algebraMap k B x)
  (w : Spec (.of B) ⟶ pullback f (Spec.algebraMap K Ω ≫ c)) [IsOpenImmersion w]
  (sq : IsPullback (Spec.map (CommRingCat.ofHom h)) w j (pullback.fst f (Spec.algebraMap K Ω ≫ c)))
  (r u : A) (et : Algebra.Etale A (Cover u)) (et' : Algebra.Etale B (Cover (h u)))
  (L : ModSheaf (Spec (.of A)) (Integral k) ⥤ ModSheaf (Spec (.of A)) (Integral k)) [L.Additive]
  (L' : ModSheaf (Spec (.of B)) (Integral k) ⥤ ModSheaf (Spec (.of B)) (Integral k))
local notation "Λ" => Integral k
local notation "M" => ModuleCat.{0} (Λ)
local notation "D" => signedTower (k:=k) r u et
local notation "E" => signedTower (k:=k) (h r) (h u) et'
local notation "s" => Spec.algebraMap K Ω ≫ c
local notation "PB" => arithmeticPullback (Spec.map (CommRingCat.ofHom h)) (M)
local notation "H" d:arg => fourierModuleCohomologyFunctor (pullback f (s)) (Λ) d

include scalars sq in
def signedCutProperFibreTower (cmp : L ⋙ (PB) ≅ (PB) ⋙ L') (d : ℕ) :
    (D) ⋙ L ⋙ extensionByZero j (Λ) ⋙ relativeDegree f (Λ) d ⋙ (rationalGeometricPoint (Ω:=Ω) c).sheafFiber ≅
      (E) ⋙ L' ⋙ fourierCompactModuleFunctor w (Λ) d := by
  let T := (D) ⋙ L ⋙ extensionByZero j (Λ)
  have : (extensionByZero j (Λ)).Additive := (extensionByZeroAdjunction j).left_adjoint_additive
  have ann (n : ℕᵒᵖ) : ∃ a : ℕ, 0 < a ∧ a • 𝟙 (T.obj n) = 0 := by
    let A := tensorCoefficientRight (signSheaf u et (Λ)) ⋙ L ⋙ extensionByZero j (Λ)
    exact ⟨2^n.unop,by positivity,coefficientAnnihilator_map A (fourierIntegralLevelDiagram_annihilator (k:=k) r n.unop)⟩
  let a := properTorsionTowerFibre f (s) T ann d ≪≫ Functor.isoWhiskerLeft
    (T ⋙ arithmeticPullback (pullback.fst f (s)) (M)) (sectionsDerivedModuleIso (pullback f (s)) (Λ) d)
  let q := Functor.isoWhiskerLeft ((D) ⋙ L) (extensionByZeroArithmeticIso sq (Λ))
  let v := Functor.isoWhiskerRight (Functor.isoWhiskerLeft (D) cmp) (extensionByZero w (Λ))
  let b := Functor.isoWhiskerRight (signedTower_baseChange h scalars r u (h r) (h u) rfl rfl et et') (L' ⋙ extensionByZero w (Λ))
  exact a ≪≫ Functor.isoWhiskerRight (q ≪≫ v ≪≫ b) (H d)

include scalars sq in
theorem signedCutFrobenius_finrank (cmp : L ⋙ (PB) ≅ (PB) ⋙ L') (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    Module.finrank ℂ ((characterTowerRealization (Ω:=Ω) c ι ψ).obj ((D) ⋙ L ⋙ extensionByZero j (Λ) ⋙ relativeDegree f (Λ) d)) =
      Module.finrank Coeff ((ModuleCat.extendScalars (specialize k ι ψ)).obj (limit ((E) ⋙ L' ⋙ fourierCompactModuleFunctor w (Λ) d))) := by
  let e := signedCutProperFibreTower f c j h scalars w sq r u et et' L L' cmp d
  let ρ := ModuleCat.extendScalars (specialize k ι ψ) ⋙ ModuleCat.extendScalars ι
  let := ι.toAlgebra
  exact (ρ.mapIso (lim.mapIso e)).toLinearEquiv.finrank_eq.trans Module.finrank_baseChange

include scalars sq in
/-- For the descended support tree, the required isomorphism of cuts is
supplied by geometric pullback, with the same choices in all degrees. -/
theorem signedSelectorFrobenius_finrank (T : OpenClosedCut (Spec (.of A))) (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    Module.finrank ℂ ((characterTowerRealization (Ω:=Ω) c ι ψ).obj ((D) ⋙ T.selector (Λ) ⋙
      extensionByZero j (Λ) ⋙ relativeDegree f (Λ) d)) = Module.finrank Coeff
      ((ModuleCat.extendScalars (specialize k ι ψ)).obj (limit ((E) ⋙ (T.pull (Spec.map (CommRingCat.ofHom h))).selector (Λ) ⋙
        fourierCompactModuleFunctor w (Λ) d))) :=
  signedCutFrobenius_finrank f c j h scalars w sq r u et et' _ _ (T.selectorBaseChange _ (Λ)) d ι ψ

variable [IsAlgClosed Ω] [Algebra Ω B] [IsSeparated (w ≫ pullback.snd f (Spec.algebraMap K Ω ≫ c))]
  [LocallyOfFiniteType (w ≫ pullback.snd f (Spec.algebraMap K Ω ≫ c))] [QuasiCompact (w ≫ pullback.snd f (Spec.algebraMap K Ω ≫ c))]

include scalars sq et' in
theorem signedSelectorStalks_finite (T : OpenClosedCut (Spec (.of A))) (O : X.Opens)
    (unit : IsUnit (h u)) (two : IsUnit (2 : Ω)) (a d : ℕ) :
    let F := (extensionByZero j (Λ)).obj ((T.selector (Λ)).obj ((D).obj (op a)))
    let p := rationalGeometricPoint (Ω:=Ω) c
    Finite (p.sheafFiber.obj ((relativeDegree f (Λ) d).obj (openLocalization O.ι F).X₁) : M) ∧
    Finite (p.sheafFiber.obj ((relativeDegree f (Λ) d).obj F) : M) ∧
    Finite (p.sheafFiber.obj ((relativeDegree f (Λ) d).obj (openLocalization O.ι F).X₃) : M) := by
  intro F p
  let G := (E).obj (op a)
  let g := Spec.map (CommRingCat.ofHom h)
  let C := T.selector (Λ)
  let C' := (T.pull g).selector (Λ)
  have : (extensionByZero j (Λ)).Additive := (extensionByZeroAdjunction j).left_adjoint_additive
  have kill : 2^a • 𝟙 F = 0 := coefficientAnnihilator_map
    (tensorCoefficientRight (signSheaf u et (Λ)) ⋙ C ⋙ extensionByZero j (Λ)) (fourierIntegralLevelDiagram_annihilator (k:=k) r a)
  have killG : 2^a • 𝟙 G = 0 := coefficientAnnihilator_map
    (tensorCoefficientRight (signSheaf (h u) et' (Λ))) (fourierIntegralLevelDiagram_annihilator (k:=k) (h r) a)
  have : Finite (regularLevelModule k a) := finite_level k a
  have lc : G.IsLocallyConstantIn _ (fun V : ModuleCat.{0} (Λ) ↦ Finite V) :=
    (signedLevel_locallyConstant (k:=k) (h r) Ω two (h u) et' unit a).mono fun _ ⟨e⟩ ↦ Finite.of_injective _ e.toLinearEquiv.injective
  let v := (signedTower_baseChange h scalars r u (h r) (h u) rfl rfl et et').app (op a)
  let cut := (T.selectorBaseChange g (Λ)).app ((D).obj (op a))
  let m := (extensionByZeroArithmeticIso sq (Λ)).app (C.obj ((D).obj (op a))) ≪≫
    (extensionByZero w (Λ)).mapIso (cut ≪≫ C'.mapIso v)
  exact properLocalizationStalks_finite f O (s) F 2 a kill w C' ((T.pull g).selector_finite (Λ)) G lc killG m d

end DimensionGrowth.Deligne
