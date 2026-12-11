/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityRegularSheafQuotients

/-! Multiplication by two factors through each reduction. This permits
testing the same reductions after additive functors which need not be exact. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EndpointOrthogonality
open ArtinSchreierTwist.FiniteCoefficients EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r : A)
local notation "T" => fourierIntegralLevelDiagram (k := k) r
local notation "p" a:arg => (T).map (homOfLE (Nat.le_succ a)).op

/-- The reverse homomorphism multiplies an upper-level class by two
after reduction; it descends uniquely through the prescribed quotient. -/
theorem phaseLevel_doubleLift (a : ℕ) : ∃ s, (p a) ≫ s = (2 : ℕ) • 𝟙 _ := by
  let Q := phaseLevel_scalarQuotient (k := k) r a
  have := Q.epi
  apply Q.exact.desc' ((2 : ℕ) • 𝟙 _)
  change ((2^a : ℕ) • 𝟙 _) ≫ ((2 : ℕ) • 𝟙 _) = 0
  rw [Preadditive.nsmul_comp,Category.id_comp,smul_smul]
  exact (pow_succ 2 a) ▸ fourierIntegralLevelDiagram_annihilator (k := k) r (a+1)

private theorem surj_of_kernel_bound {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Finite N]
    (π f : M →+ N) (onto : Function.Surjective π) (bound : ∀ x, f x = 0 → π x = 0) :
    Function.Surjective f := by
  let lift (y : N) := (onto y).choose
  have proj (y : N) : π (lift y) = y := (onto y).choose_spec
  have inj : Function.Injective (fun y ↦ f (lift y)) := by
    intro y z eq
    have h := bound (lift y - lift z) (by rw [map_sub,sub_eq_zero]; exact eq)
    simpa only [map_sub,proj,sub_eq_zero] using h
  exact Function.Surjective.of_comp (Finite.injective_iff_surjective.mp inj)

variable {C : Type*} [Category* C] [Preadditive C] {X Y : C} (v : X ⟶ Y)
    (V : C ⥤ ModuleCat.{0} (Integral k)) [V.Additive]

/-- An additive realization of a double lift is surjective when the two
realized objects have the respective regular finite sizes and exponents. -/
theorem regularReduction_epi_of_doubleLift (a : ℕ) (lift : ∃ s, v ≫ s = (2 : ℕ) • 𝟙 _)
    (hi : V.obj X ≅ regularLevelModule k (a+1)) (lo : V.obj Y ≅ regularLevelModule k a) :
    Epi (V.map v) := by
  obtain ⟨s,hs⟩ := lift
  let π := hi.hom ≫ regularReduction k a.le_succ ≫ lo.inv
  have sur : Function.Surjective π := lo.toLinearEquiv.symm.surjective.comp
    ((reduce_surjective k a.le_succ).comp hi.toLinearEquiv.surjective)
  have card : Finite ↑(regularLevelModule k a) := finite_level k a
  have : Finite ↑(V.obj Y) := Finite.of_equiv _ lo.symm.toLinearEquiv.toEquiv
  apply (ModuleCat.epi_iff_surjective _).mpr
  apply surj_of_kernel_bound π.hom.toAddMonoidHom (V.map v).hom.toAddMonoidHom sur
  intro x hx
  have h := ConcreteCategory.congr_hom (V.congr_map hs) x
  rw [Functor.map_comp,Functor.map_nsmul,V.map_id,ModuleCat.comp_apply] at h
  change V.map s (V.map v x) = (2 : ℕ) • x at h
  change V.map v x = 0 at hx
  rw [hx, map_zero] at h
  let e := hi.toLinearEquiv.toAddEquiv.trans (MonoidAlgebra.coeffAddEquiv.trans
    (Finsupp.linearEquivFunOnFinite (ZMod (2^(a+1))) (ZMod (2^(a+1))) (Multiplicative k)).toAddEquiv)
  have e' : V.obj X ≃+ (Multiplicative k → ZMod (2*2^a)) := (pow_succ' 2 a) ▸ e
  obtain ⟨y,hy⟩ := (FiniteCoefficientQuotients.annihilator_of_coordinates 2 (2^a) e' x).mp h.symm
  change π x = 0
  apply lo.toLinearEquiv.injective
  rw [← hy,map_nsmul,map_nsmul,map_zero]
  change (2^a : ℕ) • (lo.hom (π y) : Level k a) = 0
  rw [← Nat.cast_smul_eq_nsmul (Level k a)]
  have z : ((2^a : ℕ) : Level k a) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap (ZMod (2^a)) (Level k a)) (ZMod.natCast_self (2^a))
  rw [z,zero_smul]

end DimensionGrowth.EndpointOrthogonality
