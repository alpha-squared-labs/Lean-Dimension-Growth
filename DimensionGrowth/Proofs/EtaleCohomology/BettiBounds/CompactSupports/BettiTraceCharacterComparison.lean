/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiTraceCharacterSheaf
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientEpimorphisms
public import Mathlib.RingTheory.OrzechProperty

/-! The trace morphism is an isomorphism of character sheaves if the size
of the trace kernel is invertible in the coefficient ring. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open ArtinSchreierTwist EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k L : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]
    {A R : Type} [CommRing A] [Algebra k A] [Algebra L A] [IsScalarTower k L A] [CommRing R]
    (r : A) (et : Algebra.Etale A (Cover k r)) (etL : Algebra.Etale A (Cover L r))
    (ψ : AddChar k R) (χ : AddChar L R) (char_eq : ∀ a, χ a = ψ (Algebra.trace k L a))
local notation "p" => siteTraceCover k L r et etL
local notation "P" => freeSections R (Spec (.of A))
local notation "c" => Nat.card (Algebra.trace k L).toAddMonoidHom.ker
local notation "sq" => traceCharacterSquare r et etL ψ χ char_eq
local notation "u" => traceCharacterMorphism r et etL ψ χ char_eq
local notation "N₀" => normEnd r et ψ
local notation "N₁" => normEnd r etL χ

private theorem torsorTrace_surj {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra k Ω] [Algebra L Ω]
    [IsScalarTower k L Ω] (b : Ω) : Function.Surjective (traceTorsorMap (k := k) (L := L) (r := b)) := by
  let x : Fibre L b := ⟨_,(exists_root L Ω b).choose_spec⟩
  intro y
  let z := traceTorsorMap (k := k) x
  obtain ⟨a,ha⟩ := Algebra.trace_surjective k L (coordinate z y)
  refine ⟨shift x a,?_⟩
  rw [traceTorsorMap_shift,ha]
  exact Subtype.ext (coordinate_spec z y).symm

private theorem siteTraceCover_surj {Ω : Type} [Field Ω] [IsSepClosed Ω] (f : A →+* Ω) :
    Function.Surjective ((sitePointOf f).fiber.map (p)) := by
  let : Algebra k Ω := (f.comp (algebraMap k A)).toAlgebra
  let : Algebra L Ω := (f.comp (algebraMap L A)).toAlgebra
  let : IsScalarTower k L Ω := .of_algebraMap_eq fun a ↦ congrArg f (IsScalarTower.algebraMap_apply k L A a)
  let a := rootAtPoint r et f
  let b := rootAtPoint r etL f
  have eq (x : geometricLifts r etL f) : a ((sitePointOf f).fiber.map (p) x) = traceTorsorMap (k := k) (b x) := by
    apply Subtype.ext
    let z := geometricPointsEquiv L r etL f x
    change (Spec.preimage (x.left ≫ Spec.map (CommRingCat.ofHom (traceCoverPoint k L r).val))).hom (generator k r) = _
    rw [Spec.preimage_comp,Spec.preimage_map]
    exact traceCoverPoint_evaluate k L r f z
  intro y
  obtain ⟨z,hz⟩ := torsorTrace_surj (k := k) (L := L) (f r) (a y)
  exact ⟨b.symm z,a.injective ((eq _).trans (by rwa [b.apply_symm_apply]))⟩

private theorem traceCharacter_epi_at (Φ : (Spec (.of A)).smallEtaleTopology.Point.{0})
    (sur : Function.Surjective (Φ.fiber.map (p))) (unit : IsUnit ((c) : R)) :
    Epi (Φ.sheafFiber.map (u)) := by
  let T := Φ.presheafFiber (A := ModuleCat.{0} R)
  let : T.Additive := T.additive_of_preserves_binary_products
  let : Epi (Φ.fiber.map (p)) := (CategoryTheory.epi_iff_surjective _).mpr sur
  let : Epi (T.map ((P).map (p))) := by
    let : (ModuleCat.free R).IsLeftAdjoint := (ModuleCat.adj R).isLeftAdjoint
    have : Epi ((Φ.fiber ⋙ ModuleCat.free R).map (p)) := (ModuleCat.free R).map_epi _
    let e := freeFibre R _ Φ
    change Epi (((P) ⋙ T).map (p))
    rw [← NatIso.naturality_1 e.symm]
    infer_instance
  let : Invertible ((c) : R) := unit.invertible
  have scaled : Epi (T.map ((c) • (P).map (p))) := by
    rw [Functor.map_nsmul,← Nat.cast_smul_eq_nsmul R]
    infer_instance
  have : Epi (T.map (image.map (sq))) := by
    have fac := congrArg T.map (image.factor_map (sq))
    simp only [Functor.map_comp] at fac
    change T.map (factorThruImage (N₁)) ≫ T.map (image.map (sq)) = T.map ((c) • (P).map (p)) ≫ T.map (factorThruImage (N₀)) at fac
    exact epi_of_epi_fac fac
  let cmp := Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{0} R)
  change Epi (((presheafToSheaf _ _ ⋙ Φ.sheafFiber (A := ModuleCat.{0} R))).map (image.map (sq)))
  rw [← NatIso.naturality_1 cmp.symm]
  infer_instance

/-- On the whole affine base the trace-extended character sheaf and the
original character sheaf are isomorphic. -/
theorem traceCharacterMorphism_isIso (unit : IsUnit ((c) : R)) : IsIso (u) := by
  apply (geometricStalks_conservative.isIso_iff _).mpr
  intro x
  let Ω := SeparableClosure ((Spec (.of A)).residueField x)
  let s := geometricPoint x
  let f : A →+* Ω := (Spec.preimage s).hom
  have fs : Spec.map (CommRingCat.ofHom f) = s := Spec.map_preimage s
  change IsIso ((Scheme.pointSmallEtale s).sheafFiber.map (u))
  rw [← fs]
  let Φ := sitePointOf f
  let : Algebra k Ω := (f.comp (algebraMap k A)).toAlgebra
  let : Algebra L Ω := (f.comp (algebraMap L A)).toAlgebra
  let a : Fibre k (f r) := ⟨_,(exists_root k Ω (f r)).choose_spec⟩
  let b : Fibre L (f r) := ⟨_,(exists_root L Ω (f r)).choose_spec⟩
  let e := characterStalkEvaluation r et ψ f (fun _ ↦ rfl) a
  let e' := characterStalkEvaluation r etL χ f (fun _ ↦ rfl) b
  let i := e'.trans e.symm
  let g := Φ.sheafFiber.map (u)
  have : Module.Finite R ((Φ.sheafFiber (A := ModuleCat R)).obj (characterSheaf r et ψ)) := Module.Finite.equiv e.symm
  have : Epi g := traceCharacter_epi_at r et etL ψ χ char_eq Φ (siteTraceCover_surj r et etL f) unit
  exact (ConcreteCategory.isIso_iff_bijective g).mpr
    (OrzechProperty.bijective_of_surjective_of_injective i.toLinearMap g.hom i.injective ((ModuleCat.epi_iff_surjective g).mp inferInstance))

/-- In odd characteristic the kernel order is a unit over the original
finite dyadic group rings. -/
theorem traceKernel_level_isUnit (n : ℕ) (odd : ringChar k ≠ 2) :
    IsUnit ((c) : FiniteCoefficients.Level k n) := by
  have h : Nat.card (Algebra.trace k L).toAddMonoidHom.ker ∣ Fintype.card L := by
    rw [← Nat.card_eq_fintype_card]
    exact AddSubgroup.card_dvd_of_injective (Algebra.trace k L).toAddMonoidHom.ker.subtype Subtype.val_injective
  have hdim := Module.card_eq_pow_finrank (K := k) (V := L)
  rw [hdim] at h
  apply isUnit_of_dvd_unit (map_dvd (Nat.castRingHom (FiniteCoefficients.Level k n)) h)
  change IsUnit (↑((Fintype.card k) ^ Module.finrank k L) : FiniteCoefficients.Level k n)
  rw [Nat.cast_pow]
  exact (ArtinSchreierTwist.level_card_isUnit (k := k) n odd).pow (Module.finrank k L)

end DimensionGrowth.BettiPhaseGraph
