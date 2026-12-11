/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularCoverDeck
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierCyclicScalarInduction
import all DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierPolynomialSwan

/-! An induced character on the original common cover is read by inverting the
sheet label. This identifies the signs of monodromy and of geometric deck pullback. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped IntermediateField
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier ArtinSchreierInfinity
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
  (C : CommonConductorCover Q) (B : SubgroupPermutationCover D C ⊥)
local notation "G" => Gal(C.N/RatFunc (Alg k))
local notation "x₀" => curveGeometricGenericPoint (Alg k) D.u
local notation "fib" => finiteEtaleFiberFunctor (x₀)
local notation "p₀" => curveGenericMonodromy (Alg k) D.u
local notation "res" => AlgEquiv.restrictNormalHom (F := RatFunc (Alg k)) (K₁ := GenericPoint (Alg k)) C.N
variable {S : Type} [Field S] (H : Subgroup (C.N ≃ₐ[RatFunc (Alg k)] C.N)) (χ : H →* Sˣ)
namespace SubgroupPermutationCover
local notation "e" => regularSheets D C B
local notation "deck" h:arg => (fib).map ((regularOpenAction D C B (h : G)).asHom)

/-- Functions on the actual sheets that transform by the specified scalar
under every geometric deck transformation in the subgroup. -/
def regularCharacterWeights : Submodule S ((fib).obj B.cover → S) where
  carrier := {f | ∀ (h : H) t, f ((deck h) t) = (χ h : S) * f t}
  add_mem' := by intro f g hf hg h t; change f _ + g _ = _ * (f _ + g _); rw [hf,hg,mul_add]
  zero_mem' := by intro h t; exact (mul_zero _).symm
  smul_mem' := by
    intro c f hf h t
    change c * f _ = _ * (c * f _)
    rw [hf,mul_left_comm]

local notation "W" => regularCharacterWeights D C B H χ
local notation "coind" => Representation.coind H.subtype (characterLine χ)

/-- Inversion of the sheet label identifies the full coinduced module with the
simultaneous deck weight on the geometric generic fibre. -/
def coinducedRegularWeightEquiv : Representation.coindV H.subtype (characterLine χ) ≃ₗ[S] (W) where
  toFun f := ⟨fun t ↦ f.val ((e) t)⁻¹,fun h t ↦ by
    change f.val ((e) ((deck h) t))⁻¹ = _
    rw [regularOpenAction_sheets,mul_inv_rev,inv_inv]
    exact f.property h _⟩
  invFun f := ⟨fun z ↦ f.val ((e).symm z⁻¹), fun h z ↦ by
    change f.val ((e).symm ((h : G) * z)⁻¹) = (χ h : S) * f.val ((e).symm z⁻¹)
    rw [←f.property h]
    apply congrArg f.val
    apply (e).injective
    rw [(e).apply_symm_apply,regularOpenAction_sheets,(e).apply_symm_apply,mul_inv_rev]⟩
  left_inv f := Subtype.ext (funext fun z ↦ by
    change f.val ((e) ((e).symm z⁻¹))⁻¹ = f.val z
    rw [(e).apply_symm_apply,inv_inv])
  right_inv f := Subtype.ext (funext fun t ↦ by
    change f.val ((e).symm ((e) t)⁻¹⁻¹) = f.val t
    rw [inv_inv,(e).symm_apply_apply])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The preceding equivalence intertwines the original absolute Galois group
with the inverse-permutation action on the actual geometric sheets. -/
theorem coinducedRegularWeightEquiv_monodromy (γ : GeometricGroup (Alg k))
    (f : Representation.coindV H.subtype (characterLine χ)) (t : (fib).obj B.cover) :
    (coinducedRegularWeightEquiv D C B H χ ((coind) ((res) γ) f)).val t =
      (coinducedRegularWeightEquiv D C B H χ f).val (((p₀) γ)⁻¹ • t) := by
  change f.val (((e) t)⁻¹ * ((res) γ)) = f.val ((e) (((p₀) γ)⁻¹ • t))⁻¹
  have h := regularSheets_smul D C B γ⁻¹ t
  rw [map_inv,map_inv] at h
  rw [h,mul_inv_rev,inv_inv]

end SubgroupPermutationCover
end DimensionGrowth.Fourier
