/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerCoverTrivialization
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiEtaleCoverDetection

/-! Finite local models of the actual dyadic sheaves over the integral
group ring. The same finite regular module trivializes the signed and
unsigned coefficient at each precision, including precision zero. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EndpointOrthogonality
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R

/-- Local trivializations of the pullback on a surjective étale cover are
already étale local trivializations downstairs, with the same local models. -/
theorem locallyConstant_of_etaleCover {X Y : Scheme.{0}} (p : Y ⟶ X) [Etale p] [Surjective p]
    (F : ModSheaf X R) (P : ObjectProperty (M))
    (h : ((arithmeticPullback p (M)).obj F).IsLocallyConstantIn Y.smallEtaleTopology P) :
    F.IsLocallyConstantIn X.smallEtaleTopology P := by
  have terminal : IsTerminal (baseObject X) :=
    IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ g ↦ eq_toBase g)
  apply (F.isLocallyConstantIn_iff_of_isTerminal P terminal).mpr
  apply (covering_iff _).mpr
  intro x
  obtain ⟨y,hy⟩ := p.surjective x
  obtain ⟨V,g,z,hg,hz⟩ := (covering_iff _).mp
    ((((arithmeticPullback p (M)).obj F).isLocallyConstantIn_iff P).mp h (baseObject Y)) y
  obtain ⟨E,hE,⟨e⟩⟩ := (locallyConstantSieve_arithmetic (M) _ P g).mp hg
  let W := Scheme.Etale.mk (V.hom ≫ p)
  refine ⟨W,toBase W,z,(locallyConstantSieve_arithmetic (M) F P _).mpr
    ⟨E,hE,⟨(arithmeticPullbackComp (M) V.hom p).app F ≪≫ e⟩⟩,?_⟩
  rw [eq_toBase g] at hz
  exact (congrArg p hz).trans hy

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r : A)
local notation "Λ" => Integral k
local notation "X₀" => Spec (.of A)
local notation "D" => fourierIntegralLevelDiagram (k := k) r

theorem regularLevel_locallyConstant (n : ℕ) :
    ((D).obj (op n)).IsLocallyConstantIn (X₀).smallEtaleTopology
      (fun E ↦ Nonempty (E ≅ regularLevelModule k n)) := by
  let h := modPow k n
  let et := (finiteEtale_fibre k A r).1
  let L := levelSheaf r et n
  let P (E : ModuleCat.{0} (Level k n)) := Nonempty (E ≅ ModuleCat.of (Level k n) (Level k n))
  let P' (E : ModuleCat.{0} (Λ)) := Nonempty (E ≅ regularLevelModule k n)
  have lc : L.IsLocallyConstantIn _ P := characterSheaf_isLocallyLine r et _
  apply (((D).obj (op n)).isLocallyConstantIn_iff P').mpr
  intro U
  apply (X₀).smallEtaleTopology.superset_covering _ ((L.isLocallyConstantIn_iff P).mp lc U)
  intro V g hg
  obtain ⟨E,⟨a⟩,⟨e⟩⟩ := (locallyConstantSieve_arithmetic _ L P g).mp hg
  refine (locallyConstantSieve_arithmetic _ _ P' g).mpr ⟨_,⟨(ModuleCat.restrictScalars h).mapIso a⟩,⟨?_⟩⟩
  exact (pullbackRestrictCoefficients V.hom h).app L ≪≫ (restrictCoeff V.left h).mapIso e ≪≫
    (constantCommuteCompose V.left.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)).app E

/-- On the same integral coefficient ring the Kummer sign has no effect
on the isomorphism type of the étale local module at any precision. -/
theorem signedLevel_locallyConstant (K : Type) [Field K] [IsAlgClosed K] [Algebra K A]
    (two : IsUnit (2 : K)) (u : A) (et : Algebra.Etale A (KummerSign.Cover u)) (hu : IsUnit u) (n : ℕ) :
    ((signedTower (k := k) r u et).obj (op n)).IsLocallyConstantIn (X₀).smallEtaleTopology
      (fun E ↦ Nonempty (E ≅ regularLevelModule k n)) := by
  let V := KummerSign.siteObject u et
  have twoA : IsUnit (2 : A) := by simpa only [map_ofNat] using two.map (algebraMap K A)
  let b := (KummerSign.cover_finiteEtale u hu twoA).2.some
  let : Module.Finite A (KummerSign.Cover u) := Module.Finite.of_basis b
  have : Surjective V.hom := ⟨Algebra.IsIntegral.comap_surjective A (KummerSign.Cover u)⟩
  let e := (KummerSign.signedTower_onCover (k := k) K two u et hu r).app (op n)
  apply locallyConstant_of_etaleCover V.hom
  exact (arithmeticPullback_locallyConstant _ V.hom _ (regularLevel_locallyConstant (k := k) r n)).of_iso e.symm

end DimensionGrowth.BettiPhaseGraph
