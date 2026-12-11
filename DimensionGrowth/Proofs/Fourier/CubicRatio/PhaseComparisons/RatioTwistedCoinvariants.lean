/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioGeometricFundamentalGroup
public import Mathlib.RepresentationTheory.Coinvariants

/-! Twists of the actual pullback from the torus have zero coinvariants
when a deck conjugate changes the twisting character. -/

public noncomputable section
open CategoryTheory CommAlgCat Polynomial
open scoped TensorProduct
namespace DimensionGrowth

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] (U : k) (conic : Bool)
local notation "R" => LaurentPolynomial k
local notation "S" => ratioTorusSource (k:=k) U conic
variable [IsDomain (ratioTorusSource U conic)]
local notation "Ω" => AlgebraicClosure (FractionRing (S))
local notation "π" => finiteEtale_fiberMap R (S) (Ω)
local notation "post" => finiteEtale_fiberPostcomp (S) (Ω)

/-- The top-degree coinvariants vanish if the twist changes at one pair of
deck-conjugate geometric Galois elements. This holds for any torus
representation, on both ratio curves and over any coefficient field. -/
theorem ratioTorus_twistedCoinvariants (hU : U≠0) (odd : (2:k)≠0)
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (M : Representation K (Aut (FiniteEtale.fiber.{u} R (Ω))) V)
    (χ : Aut (FiniteEtale.fiber.{u} (S) (Ω)) →* Kˣ)
    (T : Representation K (Aut (FiniteEtale.fiber.{u} (S) (Ω))) V)
    (twist : ∀ g x,T g x=(χ g:K) • M (π g) x)
    (moved : ∃ g : (Ω) ≃ₐ[S] (Ω),χ (post (ratioTorusDeckConjugate U conic g))≠χ (post g)) :
    Subsingleton T.Coinvariants := by
  classical
  by_contra fail
  let : Nontrivial T.Coinvariants := not_subsingleton_iff_nontrivial.mp fail
  obtain ⟨y,ny⟩ := exists_ne (0:T.Coinvariants)
  obtain ⟨f,fy⟩ := Module.Projective.exists_dual_eq_one K ny
  let q := f.comp (Representation.Coinvariants.mk T)
  obtain ⟨v,hv⟩ := Representation.Coinvariants.mk_surjective T y
  have qv : q v=1 := by change f (Representation.Coinvariants.mk T v)=1; rw [hv,fy]
  have sur : Function.Surjective q := fun c ↦ ⟨c • v,by rw [map_smul,qv,smul_eq_mul,mul_one]⟩
  have equiv (g) (x) : q (M (π g) x)=((χ⁻¹) g:Kˣ)*q x := by
    have inv : q (T g x)=q x := by
      change f (Representation.Coinvariants.mk T (T g x))=_
      rw [Representation.Coinvariants.mk_self_apply]
      rfl
    rw [twist,map_smul,smul_eq_mul] at inv
    simp only [MonoidHom.inv_apply,Units.val_inv_eq_inv_val]
    rw [←inv,inv_mul_cancel_left₀ (χ g).ne_zero]
  obtain ⟨g,ng⟩ := moved
  have eq := ratioTorus_quotientCharacter_deck U conic hU odd M χ⁻¹ q sur equiv g
  exact ng (inv_injective eq)

end DimensionGrowth
