/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneUnitChartCoordinates
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticChartExtension
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneSignedFrobeniusTransport

/-! The powered signed spectrum on the chosen arithmetic unit-chart model,
including a change of compactification and algebraic closure. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 500000

section Coordinates
variable {k : Type} [Field k] (D C : PhaseDeckOperators k) (ψ : AddChar k ℂ) (i : ℕ)
    (ι : ℚ_[2] →+* ℂ) {V W : ModuleCat.{1} ℚ_[2]} (c : V ≅ W)
local notation "L" => ModuleCat.extendScalars.{0,0,1} ι

private theorem compare_image {x : V ⟶ V} {y : W ⟶ W} (h : x ≫ c.hom = c.hom ≫ y) (v : (L).obj V) :
    (L).map c.hom ((L).map x v) = (L).map y ((L).map c.hom v) :=
  ConcreteCategory.congr_hom (((L).map_comp x c.hom).symm.trans
    ((congrArg (L).map h).trans ((L).map_comp c.hom y))) v

private theorem coordinate_power {X : ModuleCat.{1} ℚ_[2]} {n : ℕ}
    (v : (L).obj X ≃ₗ[ℂ] (Fin n → ℂ)) (x : X ⟶ X) (y : Module.End ℂ (Fin n → ℂ))
    (h : ∀ a, v ((L).map x a) = y (v a)) (d : ℕ) (a : (L).obj X) :
    v ((L).map ((End.of x ^ d).asHom) a) = (y ^ d) (v a) := by
  have sem : Function.Semiconj v ((L).map x).hom y := h
  have power : ((End.of ((L).map x) ^ d).asHom).hom = (((L).map x).hom ^ d) :=
    (ModuleCat.endRingEquiv ((L).obj X)).map_pow _ _
  rw [map_end_pow]
  change v (((End.of ((L).map x) ^ d).asHom).hom a) = _
  rw [power,pow_apply_eq_iterate,pow_apply_eq_iterate]
  exact sem.iterate_right d a

/-- Scalar extension of the same rational comparison controls the actual
complex characteristic polynomial on each simultaneous character space. -/
theorem signedSpectrum_of_rationalComparison
    (v : (L).obj V ≃ₗ[ℂ] (Fin (D.dimension i) → ℂ))
    (w : (L).obj W ≃ₗ[ℂ] (Fin (C.dimension i) → ℂ))
    (a : PhaseDeck k → CategoryTheory.End V) (b : PhaseDeck k → CategoryTheory.End W)
    (x : V ⟶ V) (y : W ⟶ W) (d : ℕ)
    (va : ∀ t z, v ((L).map (a t).asHom z) = D.action i t (v z))
    (wb : ∀ t z, w ((L).map (b t).asHom z) = C.action i t (w z))
    (vx : ∀ z, v ((L).map x z) = D.frobenius i (v z)) (wy : ∀ z, w ((L).map y z) = C.frobenius i (w z))
    (hd : ∀ t, (a t).asHom ≫ c.hom = c.hom ≫ (b t).asHom)
    (hf : (End.of x ^ d).asHom ≫ c.hom = c.hom ≫ y) :
    C.signedSpectrum ψ i = (D.signedSpectrum ψ i).map (· ^ d) := by
  let e := v.symm.trans (((L).mapIso c).toLinearEquiv.trans w)
  apply PhaseDeckOperators.signedSpectrum_of_equivariant_power D C ψ i e _ d
  · intro z
    obtain ⟨s,rfl⟩ := v.surjective z
    rw [← coordinate_power ι v x _ vx d s]
    change w ((L).map c.hom (v.symm (v ((L).map (End.of x ^ d).asHom s)))) = _
    simp only [LinearEquiv.symm_apply_apply]
    rw [compare_image ι c hf,wy]
    change _ = C.frobenius i (w ((L).map c.hom (v.symm (v s))))
    rw [v.symm_apply_apply]
  · intro t z
    obtain ⟨s,rfl⟩ := v.surjective z
    rw [← va]
    change w ((L).map c.hom (v.symm (v ((L).map (a t).asHom s)))) = _
    simp only [LinearEquiv.symm_apply_apply]
    rw [compare_image ι c (hd t),wb]
    change _ = C.action i t (w ((L).map c.hom (v.symm (v s))))
    rw [v.symm_apply_apply]

end Coordinates

section Chart
open scoped TensorProduct
open EllipticHalving
variable {k F E R S : Type} [Field k] [Fintype k] [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra k F] [Algebra k E] [Algebra F E] [NeZero (2 : F)] [NeZero (2 : E)]
    [CommRing R] [Nontrivial R] [Algebra k R] [Algebra F R] [Algebra.FiniteType F R]
    [CommRing S] [Nontrivial S] [Algebra k S] [Algebra E S] [Algebra.FiniteType E S]
    (e : E ⊗[F] R ≃ₐ[E] S) (r s : R) (u v : S)
    (hr : baseChartRingMap e r = u) (hs : baseChartRingMap e s = v)
    (scalars : ∀ t : k, baseChartRingMap e (algebraMap k R t) = algebraMap k S t)
    (unit : IsUnit s) (unit' : IsUnit v)
    {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra E Ω] [IsScalarTower F E Ω]
    (σ : Alg F ≃ₐ[F] Ω) (τ : Alg E ≃ₐ[E] Ω)
    (p a : ℕ) [Fact p.Prime] [CharP F p] [CharP E p] (q : Fintype.card F = p^a)
    (m : ℕ) (q' : Fintype.card E = p^(a*(m+1))) (hp : 2 ≠ p) (ι : ℚ_[2] →+* ℂ)
local notation "D" => affineUnitDeckOperators k F r s unit p a q hp ι
local notation "C" => affineUnitDeckOperators k E u v unit' p (a*(m+1)) q' hp ι
local notation "J" => (unitDeckCover_arithmeticModels k F r s unit).choose
local notation "J'" => (unitDeckCover_arithmeticModels k E u v unit').choose
local notation "Lin" => rationalLim.{1} (ℓ := 2)

include σ τ hr hs scalars in
/-- Scalar extension raises every signed eigenvalue of the chosen unit-chart
model to the residue degree, with its full multiplicity, for every character. -/
theorem affineUnitDeckOperators_signedSpectrum_fieldExtension (ψ : AddChar k ℂ) (i : ℕ) :
    (C).signedSpectrum ψ i = ((D).signedSpectrum ψ i).map (· ^ (m+1)) := by
  have : LocallyOfFiniteType (Spec.algebraMap E S) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨c,dc,fc⟩ := arithmeticDeckFieldExtension e r s u v hr hs scalars (J) (J') Ω 2 (i : ℤ) p a q m q'
  obtain ⟨v₀,vd,vf⟩ := affineUnitDeckOperators_coordinates k F r s unit p a q hp ι σ i
  obtain ⟨v₁,wd,wf⟩ := affineUnitDeckOperators_coordinates k E u v unit' p (a*(m+1)) q' hp ι τ i
  exact signedSpectrum_of_rationalComparison (D) (C) ψ i ι c v₀ v₁
    (arithmeticDeckRationalAction r s (J) Ω 2 (i : ℤ))
    (arithmeticDeckRationalAction u v (J') Ω 2 (i : ℤ))
    _ _ (m+1) vd wd vf wf dc fc

end Chart
end DimensionGrowth.Deligne
