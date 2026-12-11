/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksSignedCutRanks
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksOpenAmplitude

/-! Finiteness at every dyadic precision of the canonical Stacks group
on a descended finite cut of a signed coefficient. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom BettiPhaseGraph KummerSign EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {k K Ω A B : Type} [Field k] [Fintype k] [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [CommRing A] [Nontrivial A] [Algebra k A] [CommRing B] [Nontrivial B] [Algebra k B] [Algebra Ω B] [IsNoetherian (Spec (.of B))]
    (f : Spec (.of A) ⟶ Spec (.of K)) (J : CompactificationOf (Over.mk f))
    (h : A →+* B) (scalars : ∀ x, h (algebraMap k A x) = algebraMap k B x)
    (w : Spec (.of B) ⟶ fieldBaseChange (Over.mk J.toBase) Ω) [IsOpenImmersion w]
    (sq : IsPullback (Spec.map (CommRingCat.ofHom h)) w J.immersion (fieldBaseChangeProj (Over.mk J.toBase) Ω))
    (r u : A) (et : Algebra.Etale A (Cover u)) (et' : Algebra.Etale B (Cover (h u)))
    (unit : IsUnit (h u)) (two : IsUnit (2 : Ω))
    (L : ModSheaf (Spec (.of A)) (Integral k) ⥤ ModSheaf (Spec (.of A)) (Integral k))
    (L' : ModSheaf (Spec (.of B)) (Integral k) ⥤ ModSheaf (Spec (.of B)) (Integral k)) [L'.Additive]
    [IsSeparated (w ≫ pullback.snd J.toBase (specAlgebraMap K Ω))]
    [LocallyOfFiniteType (w ≫ pullback.snd J.toBase (specAlgebraMap K Ω))]
    [QuasiCompact (w ≫ pullback.snd J.toBase (specAlgebraMap K Ω))]
local notation "Λ" => Integral k
local notation "lift" => sheafCompose (Spec (.of A)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ))
local notation "pb" => arithmeticPullback (Spec.map (CommRingCat.ofHom h)) (ModuleCat.{0} (Λ))
local notation "D" => signedTower (k:=k) r u et
local notation "E" => signedTower (k:=k) (h r) (h u) et'
local notation "H" i:arg => compactSupportSheafCohomology (Λ) f J Ω i

include scalars sq unit two et' in
theorem stacksSignedCutLevel_finite (cmp : L ⋙ (pb) ≅ (pb) ⋙ L') (cut : FourierFiniteCut L') (i : ℤ) (n : ℕᵒᵖ) :
    Finite ((((D) ⋙ L ⋙ (lift)) ⋙ (H i)).obj n) := by
  by_cases high : 0 ≤ i
  · obtain ⟨d,rfl⟩ : ∃ d : ℕ, i = d := ⟨i.toNat,by omega⟩
    let G := (E).obj n
    have : Finite (regularLevelModule k n.unop) := finite_level k n.unop
    have lc : G.IsLocallyConstantIn _ (fun V : ModuleCat.{0} (Λ) ↦ Finite V) :=
      (signedLevel_locallyConstant (k:=k) (h r) Ω two (h u) et' unit n.unop).mono fun _ ⟨e⟩ ↦ Finite.of_injective _ e.toLinearEquiv.injective
    have kill : 2^n.unop • 𝟙 G = 0 := coefficientAnnihilator_map
      (tensorCoefficientRight (signSheaf (h u) et' (Λ))) (fourierIntegralLevelDiagram_annihilator (k:=k) (h r) n.unop)
    have : QuasiCompact w := QuasiCompact.of_comp w (pullback.snd J.toBase (specAlgebraMap K Ω))
    let C := TauCeti.Compactification.ofHom w (pullback.snd J.toBase (specAlgebraMap K Ω)) rfl
    have fin : Finite ((fourierCompactModuleFunctor w (Λ) d).obj (L'.obj G)) := compactFinite_of_finiteCut C L' cut G lc 2 n.unop kill d
    let e := (stacksSignedCutFibreTower f J h scalars w sq r u et et' L L' cmp d).app n
    let q := ULift.moduleEquiv (R:=Λ) (M:=((fourierCompactModuleFunctor w (Λ) d).obj (L'.obj G)))
    exact Finite.of_injective _ (e.toLinearEquiv.trans q).injective
  · have := ModuleCat.subsingleton_of_isZero (stacksCompactSheaf_negative (Ω:=Ω) f J (((D) ⋙ L ⋙ (lift)).obj n) i (lt_of_not_ge high))
    exact inferInstanceAs (Finite (((H i).obj (((D) ⋙ L ⋙ (lift)).obj n))))

end DimensionGrowth.Deligne
