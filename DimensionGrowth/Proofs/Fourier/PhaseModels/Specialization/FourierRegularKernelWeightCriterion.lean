/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularDeckStalk
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierLisseWeightKernel
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualStalkNaturality
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierPolynomialSwan
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularCoinducedWeights

/-! The kernel of a geometric cyclic deck operator on the actual stalk
consists of the functions transforming by the character of the whole subgroup. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped IntermediateField
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier ArtinSchreierInfinity
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
  (C : CommonConductorCover Q) (B : SubgroupPermutationCover D C ⊥)
local notation "U" => (coordinatePuncturedLine (Alg k) P).toScheme
local notation "V₀" => (⟨Over.mk B.cover.hom, inferInstanceAs (Etale B.cover.hom)⟩ : (U).Etale)
local notation "η" => curveGeometricGenericPoint (Alg k) D.u
local notation "pt" => Scheme.pointSmallEtale (η).hom
local notation "sh" => (finiteEtaleFiberFunctor (η)).obj B.cover
local notation "G" => Gal(C.N/RatFunc (Alg k))
variable (S : Type) [Field S] (H : Subgroup (C.N ≃ₐ[RatFunc (Alg k)] C.N)) (χ : H →* Sˣ)
namespace SubgroupPermutationCover
local notation "oa" => regularOpenAction D C B
local notation "aut" g:arg => (Aut.unitsEndEquivAut B.cover) ((oa).toHomUnits g)
local notation "d" g:arg => (finiteEtaleToEtale (U)).mapIso (aut g).asIso
local notation "δ" g:arg => (finiteEtaleFiberFunctor (η)).map ((oa) g).asHom
local notation "M" => ModuleCat.{0} S
local notation "L" => (constantSheaf B.cover.left.smallEtaleTopology (M)).obj (ModuleCat.of S S)
local notation "Y" => (show Sheaf (U).smallEtaleTopology (M) from (etaleModuleDirectImage B.cover.hom S).obj (L))
local notation "deck" g:arg => (show (Y) ⟶ (Y) from schemeConstantDeck (V₀) S (coverDeckSchemeIso (V₀) (d g)) (MorphismProperty.Over.w (d g).hom))
local notation "W" => regularCharacterWeights D C B H χ
local notation "st" => (pt).sheafFiber (A := M)
local notation "e" => regularDirectStalk S D C B
local notation "coind" => Representation.coindV H.subtype (characterLine χ)
local notation "hDiff" h:arg => (show (Y) ⟶ (Y) from deck (h : G)) - (χ h : S) • 𝟙 (Y)
local notation "K" h:arg => kernel (hDiff h)
local instance coinducedWeightFinite : IsFinite B.cover.hom := B.cover.prop.1
local instance coinducedWeightEtale : Etale B.cover.hom := B.cover.prop.2
local instance coinducedStalkAdditive : (st).Additive := (st).additive_of_preserves_binary_products
theorem regularCharacterWeights_generator (h : H) (generator : ∀ x : H, ∃ n : ℕ, h ^ n = x) (f : (sh) → S) :
    f ∈ (W) ↔ ∀ t, f ((δ (h : G)) t) = (χ h : S) * f t := by
  constructor
  · exact fun hf ↦ hf h
  intro single
  have powers (n : ℕ) : ∀ t, f ((δ (↑(h^n) : G)) t) = ((χ (h^n) : Sˣ) : S) * f t := by
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [pow_succ',Subgroup.coe_mul,map_mul,map_mul]
      change f ((δ (h : G)) ((δ (↑(h^n) : G)) t)) = ((χ h : S) * (χ (h^n) : S)) * f t
      rw [single,ih,mul_assoc]
  intro x t
  obtain ⟨n,rfl⟩ := generator x
  exact powers n t

theorem regularDeckKernelMem_iff (h : H) (generator : ∀ x : H, ∃ n : ℕ, h ^ n = x) (v : (st).obj (Y)) :
    v ∈ ((st).map (hDiff h)).hom.ker ↔ (e) v ∈ (W) := by
  have scalar : (st).map ((χ h : S) • 𝟙 (Y)) v = (χ h : S) • v :=
    smallScalar_stalk («U» := U) (Y) (χ h : S) (η) v
  rw [LinearMap.mem_ker,Functor.map_sub]
  change (st).map (deck (h : G)) v - (st).map ((χ h : S) • 𝟙 (Y)) v = 0 ↔ _
  rw [scalar,sub_eq_zero,←(e).injective.eq_iff,(e).map_smul,regularCharacterWeights_generator D C B S H χ h generator]
  exact funext_iff.trans (forall_congr' fun t ↦
    ⟨fun hv ↦ (regularDirectStalk_deck S D C B (h : G) v t).symm.trans hv,
      fun hv ↦ (regularDirectStalk_deck S D C B (h : G) v t).trans hv⟩)

end SubgroupPermutationCover
end DimensionGrowth.Fourier
