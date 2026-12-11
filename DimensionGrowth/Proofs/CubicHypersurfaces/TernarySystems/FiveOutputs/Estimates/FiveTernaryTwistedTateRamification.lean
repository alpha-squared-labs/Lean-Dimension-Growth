/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryTwistedTateFibre
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilPunctureSwan

/-! The tensor of the character stalk and the elliptic Tate dual on the pencil.
Its geometric generic action, its ramification groups and its coinvariants use
the same point action as its closed-fibre Frobenius operators. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial WeierstrassCurve Module
open scoped Classical TensorProduct WeierstrassCurve
namespace DimensionGrowth
open EllipticArtinSchreier

private theorem fixedCodim_equiv {G V W : Type} [Group G] [AddCommGroup V] [AddCommGroup W]
    [Module Coeff V] [Module Coeff W] {ρ : Representation Coeff G V} {τ : Representation Coeff G W}
    (e : ρ.Equiv τ) (I : Subgroup G) : inertiaFixedCodim ρ I = inertiaFixedCodim τ I := by
  let A := Representation.invariants (ρ.comp I.subtype)
  let B := Representation.invariants (τ.comp I.subtype)
  have eq : A = B.comap e.toLinearEquiv.toLinearMap := by
    ext x
    change (∀ g : I, ρ (g:G) x = x) ↔ ∀ g : I, τ (g:G) (e x) = e x
    have comm (g : I) : e (ρ (g:G) x) = τ (g:G) (e x) :=
      Representation.IntertwiningMap.isIntertwining ρ τ e.toIntertwiningMap g x
    exact ⟨fun h g ↦ (comm g).symm.trans (congrArg e (h g)),
      fun h g ↦ e.injective ((comm g).trans (h g))⟩
  let f : A ≃ₗ[Coeff] B := (LinearEquiv.ofEq _ _ eq).trans (e.toLinearEquiv.ofSubmodule' B)
  exact congrArg₂ Nat.sub e.toLinearEquiv.finrank_eq f.finrank_eq

/-- Equivalent representations have the same upper-numbering Swan integral
at the very same prolongation, without a finite-image hypothesis. -/
theorem upperSwan_equiv {K V W : Type} [Field K] [AddCommGroup V] [AddCommGroup W]
    [Module Coeff V] [Module Coeff W]
    {ρ : Representation Coeff (GeometricGroup K) V} {τ : Representation Coeff (GeometricGroup K) W}
    (e : ρ.Equiv τ) (O : ValuationSubring (GenericPoint K)) : upperSwan O ρ = upperSwan O τ := by
  unfold upperSwan
  simp only [fixedCodim_equiv e]

namespace FixedSquareEllipticOpen
open ArtinSchreierTwist

variable {k F Ω : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
  [Field F] [Algebra k F] [Field Ω] [IsSepClosed Ω] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  [DecidableEq Ω] (m d e : k) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  (t : F) (f : Ring m d e →+* F)
  (over : f.comp (algebraMap k[X] (Ring m d e)) = eval₂RingHom (algebraMap k F) t)

local notation "W" => QuarticDoubleCover.curve (fixedSquareDoubleCover (algebraMap k F m)
  (algebraMap k F d) (algebraMap k F e) t)
local notation "V" => Dual Coeff (Coeff ⊗[ℤ_[2]] twoAdicTate
  (WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (W⁄Ω))))
local notation "L" => characterFibre (Ω := Ω) m d e ι ψ f
local notation "ρ" => Representation.dual (extendIntegral (pointTateAction (E := Ω) W))

/-- Galois acts on the tensor through the character sheaf's geometric
point and the dual action of the same automorphism on the elliptic tower. -/
def twistedFibreRepresentation : Representation Coeff (Gal(Ω/F)) (L ⊗[Coeff] V) := by
  let z := (exists_root k Ω (algebraMap F Ω t)).choose_spec
  let τ := coefficientTwist ρ (character (twoAdicLift ι ψ) z)
  let h := twistedFibreEquiv (Ω := Ω) m d e ι ψ t f over
  have comm := twistedFibre_intertwines m d e ι ψ t f over z
  refine { toFun := twistedFibreAction m d e ι ψ t f, map_one' := ?_, map_mul' := ?_ }
  · apply LinearMap.ext
    intro v
    apply h.injective
    exact (comm 1 v).trans (congrArg (fun a : Module.End Coeff V ↦ a (h v)) (map_one τ))
  · intro g g'
    apply LinearMap.ext
    intro v
    apply h.injective
    change h (twistedFibreAction m d e ι ψ t f (g*g') v) = h
      (twistedFibreAction m d e ι ψ t f g (twistedFibreAction m d e ι ψ t f g' v))
    rw [comm, comm g, comm g']
    exact congrArg (fun a : Module.End Coeff V ↦ a (h v)) (map_mul τ g g')

/-- The comparison is an equivalence of representations for every AS root. -/
def twistedFibreRepresentationEquiv {z : Ω} (root : z ^ Fintype.card k - z = algebraMap F Ω t) :
    (twistedFibreRepresentation (Ω := Ω) m d e ι ψ t f over).Equiv
      (coefficientTwist ρ (character (twoAdicLift ι ψ) root)) :=
  .mk (twistedFibreEquiv m d e ι ψ t f over)
    (fun g ↦ LinearMap.ext (twistedFibre_intertwines m d e ι ψ t f over root g))

section Generic

local notation "F₀" => RatFunc (Alg k)
local notation "Ω₀" => GenericPoint (Alg k)

abbrev genericTwistedRepresentation :=
  twistedFibreRepresentation (Ω := Ω₀) m d e ι ψ RatFunc.X
    (genericEvaluation m d e) (genericEvaluation_over m d e)

variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
  (large : 3 < p) (nt : ψ ≠ 1)

/-- Rank of the tensor on the geometric generic point of the discriminant open. -/
theorem genericTwisted_rank :
    finrank Coeff (characterFibre (Ω := Ω₀) m d e ι ψ (genericEvaluation m d e) ⊗[Coeff]
      Dual Coeff (Coeff ⊗[ℤ_[2]] curveTate (fixedSquareGenericCurve m d e))) = 2 :=
  (twistedFibreEquiv (Ω := Ω₀) m d e ι ψ RatFunc.X
    (genericEvaluation m d e) (genericEvaluation_over m d e)).finrank_eq.trans (geometricGeneric_ranks m d e).2.2

include large nt in
/-- Geometric coinvariants vanish on the tensor with the actual character stalk. -/
theorem genericTwisted_coinvariants : Subsingleton (genericTwistedRepresentation m d e ι ψ).Coinvariants := by
  let root := (exists_root k Ω₀ (algebraMap F₀ Ω₀ RatFunc.X)).choose_spec
  let h := twistedFibreRepresentationEquiv m d e ι ψ RatFunc.X
    (genericEvaluation m d e) (genericEvaluation_over m d e) root
  let σ := genericTwistedRepresentation m d e ι ψ
  let τ := coefficientTwist (extendIntegral (curveTateAction (fixedSquareGenericCurve m d e))).dual
    (character (twoAdicLift ι ψ) root)
  let : Subsingleton τ.Coinvariants :=
    (twoAdicLift_tateCoinvariants large (fixedSquareGenericCurve m d e) ι ψ nt root).2
  let u := Representation.Coinvariants.map τ σ h.symm.toIntertwiningMap
  apply Function.Surjective.subsingleton (f := u)
  intro x
  obtain ⟨v,rfl⟩ := Representation.Coinvariants.mk_surjective σ x
  exact ⟨Representation.Coinvariants.mk τ (h v),
    congrArg (Representation.Coinvariants.mk σ) (h.symm_apply_apply v)⟩

include large nt in
/-- Sum of Swan conductors of the tensor at the distinct geometric punctures. -/
theorem genericTwisted_swan_sum :
    ∑ x ∈ kloostermanPunctures (fixedSquareDiscriminant m d e),
      upperSwan (extendedParameterPlace x) (genericTwistedRepresentation m d e ι ψ) ≤ 2 := by
  let root := (exists_root k Ω₀ (algebraMap F₀ Ω₀ RatFunc.X)).choose_spec
  let h := twistedFibreRepresentationEquiv m d e ι ψ RatFunc.X
    (genericEvaluation m d e) (genericEvaluation_over m d e) root
  exact (Finset.sum_congr rfl (fun x _ ↦ upperSwan_equiv h (extendedParameterPlace x))).le.trans
    (pencilSwan_sum large m d e ι ψ nt root)

end Generic
end FixedSquareEllipticOpen
end DimensionGrowth
