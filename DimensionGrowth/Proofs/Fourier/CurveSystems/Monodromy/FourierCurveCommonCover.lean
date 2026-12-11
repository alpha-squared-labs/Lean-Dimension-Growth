/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineConstituents

/-! A single finite Galois cover for all residual constituents of an integral curve
system. Its normalized places and upper groups are fixed before the constituent is chosen. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory Module
open scoped WithZero TensorProduct
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity FixedSquareEllipticOpen
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section Subquotient
variable {K S V M : Type} [Field K] [Field S] [AddCommGroup V] [Module S V]
    [AddCommGroup M] [Module S M] {ρ : Representation S (GeometricGroup K) V}
    {σ : Representation S (GeometricGroup K) M}

/-- Every element trivializing the full generic fibre trivializes every iterated subquotient. -/
theorem GenericSubquotient.ker_le (h : GenericSubquotient ρ σ) : ρ.ker ≤ σ.ker := by
  induction h with
  | self => exact le_rfl
  | sub _ N ih =>
    intro g hg
    exact LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (ih hg) x.val)
  | quotient _ N ih =>
    intro g hg
    apply LinearMap.ext
    intro x
    obtain ⟨w,rfl⟩ := N.toSubmodule.mkQ_surjective x
    exact congrArg N.toSubmodule.mkQ (LinearMap.congr_fun (ih hg) w)
end Subquotient

attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {L : E.curveSystem k P} {Q : CurveReduction E L} (D : DescendedCurveCohomology Q)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "F₀" => RatFunc (Alg k)
local notation "Ω" => GenericPoint (Alg k)
local notation "Fields" => FiniteGaloisIntermediateField (F₀) (Ω)
local notation "ρ₀" => extendLattice (κ) Q.ρ

/-- A finite level and normalized places which compute every subquotient's absolute Swan integral. -/
structure CommonConductorCover (Q : CurveReduction E L) where
  N : FiniteGaloisIntermediateField (RatFunc (Alg k)) (GenericPoint (Alg k))
  w : P → Valuation N ℤᵐ⁰
  normalized : ∀ x, Function.Surjective (w x)
  above : ∀ x, (Q.O x).comap (algebraMap N (GenericPoint (Alg k))) = (w x).valuationSubring
  trivializes : (AlgEquiv.restrictNormalHom (F := RatFunc (Alg k)) (K₁ := GenericPoint (Alg k)) N).ker ≤
    (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).ker

include D in
/-- Existence uses the entire residual lattice and all its labelled punctures only once. -/
theorem DescendedCurveCohomology.commonConductorCover : Nonempty (CommonConductorCover Q) := by
  have : Finite ((κ) ⊗[Q.R] Q.V) := Module.finite_of_finite (κ)
  obtain ⟨N,τ,w,factor,places⟩ := finiteLevelConductors (ρ₀) D.continuous Q.O
    (fun x ↦ parameterPlace x.val) (fun x ↦ parameterPlace_surjective x.val) D.above
    (fun x ↦ coordinatePlaceResidue_closed x.val)
  refine ⟨⟨N,w,fun x ↦ (places x).1,fun x ↦ (places x).2.1,?_⟩⟩
  intro g hg
  change (ρ₀) g = 1
  rw [← factor]
  change τ (AlgEquiv.restrictNormalHom N g) = 1
  rw [show AlgEquiv.restrictNormalHom N g = 1 from hg, map_one]

variable (C : CommonConductorCover Q) {M : Type} [AddCommGroup M] [Module (IsLocalRing.ResidueField Q.R) M]
    {σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) M}

/-- The induced representation on the common finite Galois group, on the unchanged coefficient module. -/
@[expose] def CommonConductorCover.action (h : GenericSubquotient (ρ₀) σ) :
    Representation (κ) (Gal(C.N/(F₀))) M :=
  let f : GeometricGroup (Alg k) →* Gal(C.N/(F₀)) := AlgEquiv.restrictNormalHom C.N
  let e := QuotientGroup.quotientKerEquivOfSurjective f (AlgEquiv.restrictNormalHom_surjective _)
  (QuotientGroup.lift f.ker σ (C.trivializes.trans h.ker_le)).comp e.symm.toMonoidHom

theorem CommonConductorCover.action_comp (h : GenericSubquotient (ρ₀) σ) :
    (C.action h).comp (AlgEquiv.restrictNormalHom C.N) = σ := by
  let f : GeometricGroup (Alg k) →* Gal(C.N/(F₀)) := AlgEquiv.restrictNormalHom C.N
  let e := QuotientGroup.quotientKerEquivOfSurjective f (AlgEquiv.restrictNormalHom_surjective _)
  apply MonoidHom.ext
  intro g
  change QuotientGroup.lift f.ker σ (C.trivializes.trans h.ker_le) (e.symm (f g)) = σ g
  rw [← show e (QuotientGroup.mk g) = f g from rfl,e.symm_apply_apply]
  rfl

include D in
/-- Herbrand compatibility gives exact local conductors on this cover at every named point,
including for constituents that factor through a proper quotient. -/
theorem CommonConductorCover.swan (h : GenericSubquotient (ρ₀) σ) (x : P) :
    coefficientSwan (Q.O x) σ = quotientUpperSwan (F₀) (C.w x) (C.action h) := by
  have := coordinatePlaceResidue_closed x.val
  apply coefficientSwan_eq_of_finiteHerbrand (Q.O x) C.N (C.w x) (C.above x)
    (fun t _ {_ _} le ↦ finiteRestriction_map_upper _ (parameterPlace x.val)
      (parameterPlace_surjective x.val) (D.above x) t le)
  rw [C.action_comp]
  exact Representation.Equiv.refl _

end DimensionGrowth.Fourier
