/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierZariskiGerms
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.FieldTheory.SeparableClosure

/-! Separability of the fraction field of the geometric local ring. Over
a field the image of an affine étale neighbourhood factors through a
finite separable residue field of its scalar extension. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace DimensionGrowth.EtaleCompactSections

private theorem separable_etale_image {A B F E : Type} [CommRing A] [CommRing B]
    [Field F] [Field E] [Algebra A B] [Algebra.Etale A B] [Algebra A F] [Algebra F E]
    [Algebra A E] [IsScalarTower A F E] (h : B →ₐ[A] E) (b : B) : IsSeparable F (h b) := by
  let v := AlgHom.liftEquiv A F B E h
  let I := RingHom.ker v.toRingHom
  have : I.IsPrime := RingHom.ker_isPrime _
  let z := Ideal.Quotient.mk I (1 ⊗ₜ[A] b)
  have sep := Algebra.IsSeparable.isSeparable F z
  have hz := sep.map (Ideal.kerLiftAlg v) (Ideal.kerLiftAlg_injective v)
  change IsSeparable F (v (1 ⊗ₜ[A] b)) at hz
  simpa only [v,AlgHom.liftEquiv_tmul,one_smul] using hz

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} [IsAffine X] {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
local notation "A" => Γ(X,⊤)
local notation "G" => etaleCartierRingGerm s

/-- Every germ mapping to a field over F is separable over F when the
maps on global functions agree. This applies in particular inside the
generic field of a geometric trait. -/
theorem geometricGerm_separable_image {F E : Type} [Field F] [Field E]
    [Algebra A F] [Algebra F E] [Algebra A E] [IsScalarTower A F E] (g : G →+* E)
    (compat : g.comp (baseEtaleRingHom s) = algebraMap A E) (b : G) :
    IsSeparable F (g b) := by
  obtain ⟨U,hU,x,a,rfl⟩ := affineRingGermRepresentative s (etaleRingSections X) b
  let B : Type := Γ(U.left,⊤)
  let t : U.left ⟶ X := U.hom
  let : Algebra A B := t.appTop.hom.toAlgebra
  have : Algebra.Etale A B := HasRingHomProperty.appTop (P := @Etale) t U.prop
  let θ := ((Scheme.pointSmallEtale s).toPresheafFiber U x (etaleRingSections X)).hom
  let h : B →ₐ[A] E := { toRingHom := g.comp θ, commutes' := fun c ↦
    (congrArg g (etaleRingGerm_appTop s U x c)).trans (DFunLike.congr_fun compat c) }
  exact separable_etale_image (F := F) h a

/-- Passing to fractions preserves separability of all germs. -/
theorem geometricGerm_separable_fraction {F E : Type} [Field F] [Field E] [Algebra G E]
    [IsFractionRing G E] [Algebra A F] [Algebra F E] [Algebra A E] [IsScalarTower A F E]
    (compat : (algebraMap G E).comp (baseEtaleRingHom s) = algebraMap A E) :
    Algebra.IsSeparable F E := by
  constructor
  intro z
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective G z
  exact (separableClosure F E).div_mem (geometricGerm_separable_image (F := F) s _ compat a)
    (geometricGerm_separable_image (F := F) s _ compat b)

end DimensionGrowth.EtaleCompactSections
