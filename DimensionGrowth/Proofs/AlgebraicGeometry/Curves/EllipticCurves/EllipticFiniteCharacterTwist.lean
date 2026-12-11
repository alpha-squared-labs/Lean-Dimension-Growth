/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticTwoAdicTate
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierFiniteCharacterSwan

/-! The original additive character of a finite field on the Tate module.
Over any extension of the constants, an element fixing the entire
two-power torsion tower acts nontrivially on the character of the
q-element Artin–Schreier torsor. -/

@[expose] public noncomputable section
open scoped Classical WeierstrassCurve TensorProduct
namespace DimensionGrowth.EllipticArtinSchreier

variable {p : ℕ} [hp : Fact p.Prime]
variable {k K : Type} [Field k] [Fintype k] [CharP k p] [Algebra (ZMod p) k] [Field K] [Algebra k K]

private theorem linearAS_onto_root {K : Type} [Field K] [CharP K p]
    (c : K) (nc : c ≠ 0) (z : GenericPoint K)
    (root : z^p-z = algebraMap (RatFunc K) (GenericPoint K) (RatFunc.C c*RatFunc.X)) :
    letI : CharP (RatFunc K) p := charP_of_injective_algebraMap (algebraMap K (RatFunc K)).injective p
    Function.Surjective (TauCeti.ArtinSchreier.translationHom root) := by
  have : CharP (RatFunc K) p := charP_of_injective_algebraMap (algebraMap K (RatFunc K)).injective p
  obtain ⟨y,f,eq,onto,move⟩ := linearAS_translation (p:=p) c nc
  rw [← TauCeti.ArtinSchreier.translationHom_eq_of_same_u eq root]
  have tower : CharP (GenericPoint K) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc K) (GenericPoint K)).injective p
  have same : TauCeti.ArtinSchreier.translationHom eq = f := by
    ext g
    apply Multiplicative.toAdd.injective
    apply (ZMod.castHom dvd_rfl (GenericPoint K)).injective
    exact add_left_cancel ((TauCeti.ArtinSchreier.aut_apply_eq_add_translationHom eq g).symm.trans (move g))
  exact same ▸ onto

/-- For the supplied root of z^q−z=t and the supplied nontrivial
2-adic-valued character of k, one automorphism fixes every torsion
level and acts by a nontrivial scalar on the original AS twist.
The constants K can be taken to be an algebraic closure of k. -/
theorem finiteCharacter_fixesTate (large : 3 < p) (W : WeierstrassCurve (RatFunc K))
    (ψ : AddChar k Coeff) (nt : ψ ≠ 1) (z : GenericPoint K)
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X) :
    ∃ g : GeometricGroup K, ArtinSchreierTwist.character ψ root g ≠ 1 ∧ curveTateAction W g = 1 := by
  let F := RatFunc K
  let Ω := GenericPoint K
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  obtain ⟨θ,h,ntθ,nh,phase⟩ := ArtinSchreierInfinity.finiteField_trace_factor (p:=p) ψ nt
  let c := algebraMap k K h
  let w := ArtinSchreierInfinity.traceRoot p h z
  have pole : w^p-w = algebraMap F Ω (RatFunc.C c * RatFunc.X) := by
    have eq := ArtinSchreierInfinity.traceRoot_equation (p:=p) h root
    rw [IsScalarTower.algebraMap_apply k K (RatFunc K) h,RatFunc.algebraMap_eq_C] at eq
    exact eq
  let f := TauCeti.ArtinSchreier.translationHom pole
  have onto := linearAS_onto_root c ((map_ne_zero _).mpr nh) w pole
  have move := TauCeti.ArtinSchreier.aut_apply_eq_add_translationHom pole
  obtain ⟨g, pre, fix⟩ := ellipticTwoPower_AS_independence large W w f onto move (Multiplicative.ofAdd 1)
  refine ⟨g, ?_, curveTateAction_one_of_torsion W g fix⟩
  let a := (ArtinSchreierTwist.translation root g).toAdd
  have one : Algebra.trace (ZMod p) k (h*a) = 1 := by
    apply (ZMod.castHom dvd_rfl Ω).injective
    have d := ArtinSchreierInfinity.traceRoot_displacement (p:=p) h root g
    change g w - w = (ZMod.cast (Algebra.trace (ZMod p) k (h*a)):Ω) at d
    have m := move g
    change g w = w + (ZMod.cast (f g).toAdd : Ω) at m
    rw [pre] at m
    change g w = w + (ZMod.cast (1:ZMod p):Ω) at m
    change (ZMod.cast (Algebra.trace (ZMod p) k (h*a)):Ω) = (ZMod.cast (1:ZMod p):Ω)
    linear_combination m - d
  intro trivial
  change (_ : Coeffˣ)⁻¹ = 1 at trivial
  have cv := congrArg Units.val (inv_eq_one.mp trivial)
  change ψ a = 1 at cv
  rw [phase a,one] at cv
  exact ((AddChar.zmod_char_ne_one_iff p θ).mp ntθ) cv

/-- Twisting either the actual covariant Tate representation or its
contragredient by the same finite-field character gives zero geometric
coinvariants. The second representation is the one used for elliptic H¹. -/
theorem finiteCharacter_coinvariants (large : 3 < p) (W : WeierstrassCurve (RatFunc K))
    (ψ : AddChar k Coeff) (nt : ψ ≠ 1) (z : GenericPoint K)
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X) :
    let ρ := extendIntegral (curveTateAction W)
    let χ := ArtinSchreierTwist.character ψ root
    Subsingleton (coefficientTwist ρ χ).Coinvariants ∧
      Subsingleton (coefficientTwist ρ.dual χ).Coinvariants := by
  intro ρ χ
  obtain ⟨g,non,trivial⟩ := finiteCharacter_fixesTate large W ψ nt z root
  have fixed : ρ g = 1 := by
    change (curveTateAction W g).baseChange Coeff = 1
    rw [trivial,LinearMap.baseChange_one]
  have inverse : ρ g⁻¹ = 1 := by
    have product := map_mul ρ g g⁻¹
    rwa [mul_inv_cancel,map_one,fixed,one_mul,eq_comm] at product
  refine ⟨coefficientTwist_coinvariants ρ χ g fixed non,coefficientTwist_coinvariants ρ.dual χ g ?_ non⟩
  rw [Representation.dual_apply,inverse]
  rfl

end DimensionGrowth.EllipticArtinSchreier
