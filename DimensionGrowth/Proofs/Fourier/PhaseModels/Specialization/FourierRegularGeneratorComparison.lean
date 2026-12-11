/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularSameKernelRanks
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveFirstRankComparison
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupPermutationCover

/-! The first-rank comparison follows from identifying actual coinduced
compact cohomology with generator weights of the regular covering. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Module TauCeti
open scoped Classical
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier ArtinSchreierInfinity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q) (C : CommonConductorCover Q)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "Γ" => Gal(C.N/(RatFunc (Alg k)))
local notation "res" => (AlgEquiv.restrictNormalHom (F := RatFunc (Alg k)) (K₁ := GenericPoint (Alg k)) C.N)
local notation "induce" h:arg η:arg => Representation.coind (Subgroup.subtype h) (characterLine η)

/-- On one unramified common cover the coinduced characters have the same
compact first rank at all equal-kernel pairs. -/
theorem SubgroupPermutationCover.firstRanks_of_generatorWeights (B : SubgroupPermutationCover D C ⊥)
    (odd : ringChar k ≠ 2)
    (weight : ∀ (H : Subgroup (Γ)) (S : Type) [Field S] [Finite S] [CharP S 2] (χ : H →* Sˣ)
      (h : H), (∀ x : H, ∃ n : ℕ, h^n=x) → Odd (orderOf (h : Gal(C.N/RatFunc (Alg k)))) →
      ∀ A : GenericCurveLocalSystem (Alg k) D.u ((induce H χ).comp (res)),
        finrank S ((fourierCompactModuleFunctor D.u S 1).obj A.F) =
          finrank S (Module.End.eigenspace (((fourierCompactModuleFunctor D.u S 1).map
            (schemeConstantDeck ((finiteEtaleToEtale _).obj B.cover) S (SubgroupPermutationCover.regularOpenDeck D C B (h : Gal(C.N/RatFunc (Alg k))))
              (SubgroupPermutationCover.regularOpenDeck_over D C B h))).hom) (χ h : S))) :
    SameKernelFirstRankComparisons D C := by
  classical
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  intro H cyc hc S _ _ _ α β ntα ntβ same _ A A'
  let : CharP S 2 := charP_of_injective_algebraMap (algebraMap (κ) S).injective 2
  let : IsCyclic H := cyc
  obtain ⟨h,gen⟩ := IsCyclic.exists_generator (α:=H)
  have powers (x : H) : ∃ n : ℕ, h^n=x := mem_powers_iff_mem_zpowers.mpr (gen x)
  have sub : orderOf (h : Gal(C.N/RatFunc (Alg k))) = orderOf h :=
    orderOf_injective H.subtype H.subtype_injective h
  have dv := sub.dvd.trans (orderOf_dvd_natCard h)
  have oddh : Odd (orderOf (h : Gal(C.N/RatFunc (Alg k)))) :=
    Nat.not_even_iff_odd.mp (fun e ↦ hc (e.two_dvd.trans dv))
  exact (weight H S α h powers oddh A).trans
    ((B.regularDirectImageSameKernelRanks D C S H hc h α β same).trans
      (weight H S β h powers oddh A').symm)


end DimensionGrowth.Fourier
