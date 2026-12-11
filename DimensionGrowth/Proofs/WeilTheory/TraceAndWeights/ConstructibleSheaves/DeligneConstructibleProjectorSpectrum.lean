/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleSignedValue
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleStackScalars
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneUnitDeckOperators

/-! A character-equivariant retract over the dyadic coefficient field
has the arithmetic signed characteristic polynomial after embedding in ℂ. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem extensionScalar {R S : Type} [Field R] [Field S] (ρ : R →+* S)
    {M N : ModuleCat.{1} R} (a : M ⟶ N) (z : R) :
    (ModuleCat.extendScalars.{0,0,1} ρ).map (z • a) = ρ z • (ModuleCat.extendScalars.{0,0,1} ρ).map a := by
  let := ρ.toAlgebra
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change (1:S) ⊗ₜ[R] (z • a.hom x) = (ρ z * 1) ⊗ₜ[R] (a.hom x)
  exact (TensorProduct.smul_tmul (R := R) z (1:S) (a.hom x)).symm

section Restriction
variable {K : Type} [Field K] {U W : ModuleCat.{1} K} {V : Type*} [AddCommGroup V] [Module K V]
    (r : Retract U W) (e : W ≃ₗ[K] V) (I : Submodule K V) (p : Module.End K V) (hp : LinearMap.IsProj I p)
    (project : ∀ x, e (r.i (r.r x)) = p (e x))
include hp project in
private theorem projectedRetract_coordinates : ∃ c : U ≃ₗ[K] I, ∀ x, (c x : V) = e (r.i x) := by
  let h := e.toLinearMap.comp r.i.hom
  have hi : Function.Injective h := e.injective.comp ((ModuleCat.mono_iff_injective r.i).mp inferInstance)
  have split (x : U) : r.r (r.i x) = x := ConcreteCategory.congr_hom r.retract x
  have mem (x : U) : h x ∈ I := hp.mem_iff_map_id.mpr (by
    change p (e (r.i x)) = e (r.i x)
    rw [← project,split])
  let l := h.codRestrict I mem
  have bij : Function.Bijective l := ⟨fun _ _ h ↦ hi (congrArg Subtype.val h),?_⟩
  · exact ⟨LinearEquiv.ofBijective l bij,fun _ ↦ rfl⟩
  · intro y
    obtain ⟨z,hz⟩ := e.surjective (y:V)
    exact ⟨r.r z,Subtype.ext ((project z).trans ((congrArg p hz).trans (hp.map_id y y.property)))⟩
end Restriction

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {U W : ModuleCat.{1} Coeff} [Module.Finite Coeff U] (s : Retract U W) (u : U ⟶ U) (w : W ⟶ W)
    (inc : u ≫ s.i = s.i ≫ w) (act : PhaseDeck k → (W ⟶ W)) (D : PhaseDeckOperators k) (i : ℕ)
local notation "ext₁" => ModuleCat.extendScalars.{0,0,1} ι
local notation "wt" g:arg => stacksSignedValue ι ψ g
variable (project : (Fintype.card (PhaseDeck k):Coeff)⁻¹ • (∑ g : PhaseDeck k, stacksSignedValue ι ψ g • act g) = s.r ≫ s.i)
    (e : (ModuleCat.extendScalars.{0,0,1} ι).obj W ≃ₗ[ℂ] (Fin (D.dimension i) → ℂ))
    (decks : ∀ g x, e ((ModuleCat.extendScalars.{0,0,1} ι).map (act g) x) = D.action i g (e x))
    (frob : ∀ x, e ((ModuleCat.extendScalars.{0,0,1} ι).map w x) = D.frobenius i (e x))

include inc project decks frob in
theorem retractArithmeticCharacter_charpoly : u.hom.charpoly.map ι = (D.signedFrobenius ψ i).charpoly := by
  let extF := ext₁
  have : extF.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj ι).isLeftAdjoint
  have : PreservesBinaryBiproducts extF := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : extF.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let := ι.toAlgebra
  have : Module.Finite ℂ ((ext₁).obj U) := inferInstanceAs (Module.Finite ℂ (ℂ ⊗[Coeff] U))
  let sr := s.map extF
  let G := PhaseDeck k
  let χ := arithmeticDeckCharacter ψ
  let ρ := characterTwist (D.action i) χ
  let := invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card G:ℂ) ≠ 0)
  have form : ρ.averageMap = (Fintype.card G:ℂ)⁻¹ • ∑ g : G, χ g • D.action i g := by
    simp [ρ,G,Representation.averageMap,GroupAlgebra.average,_root_.map_sum,characterTwist]
  have proj : ∀ x, e (sr.i (sr.r x)) = ρ.averageMap (e x) := by
    intro x
    have eq := congrArg extF.map project.symm
    simp only [extF,Functor.map_comp,extensionScalar,(ModuleCat.extendScalars.{0,0,1} ι).map_sum,map_inv₀,map_natCast] at eq
    change e ((extF.map s.r ≫ extF.map s.i) x) = _
    rw [eq,form]
    change e (((Fintype.card G:ℂ)⁻¹ • (∑ g : G, ι (wt g) • extF.map (act g))).hom x) = _
    simp only [ModuleCat.hom_smul,ModuleCat.hom_sum,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
    apply congrArg
    apply Finset.sum_congr rfl
    intro g _
    have val : ι (wt g) = χ g := stacksSignedValue_complex ι ψ g
    rw [val,decks]
  obtain ⟨c,coords⟩ := projectedRetract_coordinates sr e ρ.invariants ρ.averageMap ρ.isProj_averageMap proj
  have invol : c.conj (extF.map u).hom = D.signedFrobenius ψ i := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := c.surjective y
    apply Subtype.ext
    change (c ((extF.map u).hom (c.symm (c x))) : Fin (D.dimension i) → ℂ) = D.frobenius i (c x : Fin (D.dimension i) → ℂ)
    rw [c.symm_apply_apply,coords,coords,← frob]
    apply congrArg e
    exact ConcreteCategory.congr_hom (((extF.map_comp _ _).symm.trans ((extF.congr_map inc).trans (extF.map_comp _ _)))) x
  rw [← invol,LinearEquiv.charpoly_conj]
  exact (u.hom.charpoly_baseChange ℂ).symm

end DimensionGrowth.Deligne
