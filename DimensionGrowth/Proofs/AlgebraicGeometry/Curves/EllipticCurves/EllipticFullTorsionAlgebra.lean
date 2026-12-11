/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionStalkLimit
public import TauCeti.Algebra.Algebra.Prod
public import Mathlib.RingTheory.Etale.Pi

/-! The finite étale algebra for all points killed by a fixed power of two.
Its points over every field, including the residue fields of finite étale
algebras on the generic fibre, recover the entire torsion subgroup. -/

@[expose] public noncomputable section
open WeierstrassCurve
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open DimensionGrowth.EllipticArtinSchreier (TwoLevel)
open scoped Classical WeierstrassCurve
namespace DimensionGrowth.EllipticHalving

variable {R : Type} [CommRing R]

private theorem etaleProd (A B : CommAlgCat.{0} R) [Algebra.Etale R A] [Algebra.Etale R B] :
    Algebra.Etale R (A × B) := by
  let T : Bool → CommAlgCat R := fun u ↦ if u then A else B
  let (u : Bool) : Algebra.Etale R (T u) := by cases u <;> simp [T] <;> infer_instance
  let f : (∀ u, T u) →ₐ[R] A × B := (Pi.evalAlgHom R (fun u ↦ (T u : Type)) true).prod
    (Pi.evalAlgHom R (fun u ↦ (T u : Type)) false)
  apply Algebra.Etale.of_equiv (AlgEquiv.ofBijective f ?_)
  constructor
  · intro x y h
    funext u
    cases u
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  · exact fun z ↦ ⟨fun u ↦ Bool.rec (motive := fun u ↦ (T u : Type)) z.2 z.1 u,rfl⟩

variable [Nontrivial R] (a b c i : R) (half : 2*i = 1) (smooth : (curve a b c).IsElliptic)
local notation "T" => tower a b c i half smooth

/-- The identity component together with each exact-order component. -/
def fullAlgebra : ℕ → CommAlgCat.{0} R
  | 0 => .of R R
  | n+1 => .of R (fullAlgebra n × (T n).Carrier)

local notation "B" => fullAlgebra a b c i half smooth

instance fullAlgebra_finite (n : ℕ) : Module.Finite R (B n) := by
  induction n with
  | zero => exact inferInstanceAs (Module.Finite R R)
  | succ n ih =>
    let := Module.Finite.of_basis (T n).basis.some
    exact inferInstanceAs (Module.Finite R ((B n) × (T n).Carrier))

instance fullAlgebra_etale (n : ℕ) : Algebra.Etale R (B n) := by
  induction n with
  | zero => exact inferInstanceAs (Algebra.Etale R R)
  | succ n ih => exact etaleProd (B n) (.of R (T n).Carrier)

variable {k : Type} [Field k] (φ : R →+* k)

def joinPoints (A C : CommAlgCat.{0} R) :
    Above (algebraMap R A) φ ⊕ Above (algebraMap R C) φ → Above (algebraMap R (A × C)) φ :=
  Sum.elim (fun x ↦ ⟨x.val.comp (RingHom.fst A C),x.property⟩)
    (fun y ↦ ⟨y.val.comp (RingHom.snd A C),y.property⟩)

omit [Nontrivial R] in
theorem joinPoints_bijective (A C : CommAlgCat.{0} R) : Function.Bijective (joinPoints φ A C) := by
  constructor
  · rintro (x | x) (y | y) h <;> have q := congrArg Subtype.val h
    · exact congrArg Sum.inl (Subtype.ext (RingHom.comp_fst_injective q))
    · exact (RingHom.comp_fst_ne_comp_snd x.val y.val q).elim
    · exact (RingHom.comp_fst_ne_comp_snd y.val x.val q.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (RingHom.comp_snd_injective q))
  · rintro ⟨x,h⟩
    rcases x.exists_eq_comp_fst_or_snd with ⟨u,rfl⟩ | ⟨v,rfl⟩
    · exact ⟨.inl ⟨u,h⟩,rfl⟩
    · exact ⟨.inr ⟨v,h⟩,rfl⟩

variable [DecidableEq k] [NeZero (2:k)]
local notation "G" => WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (curve (φ a) (φ b) (φ c)))

/-- This equivalence uses no algebraic-closure assumption. The primitive
summand is sent to the coordinates of its tautological point. -/
def fullAlgebraPoints : (n : ℕ) → Above (algebraMap R (B n)) φ ≃ TwoLevel G n
  | 0 =>
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨φ,RingHom.comp_id _⟩
      left_inv := fun x ↦ Subtype.ext x.property.symm
      right_inv := fun x ↦ Subtype.ext (by simpa using (AddSubgroup.torsionBy.nsmul_iff.mp x.property).symm) }
  | n+1 =>
    (Equiv.ofBijective _ (joinPoints_bijective φ (B n) (.of R (T n).Carrier))).symm.trans
      ((Equiv.sumCongr (fullAlgebraPoints n) (towerPointsEquiv smooth φ i half n)).trans (splitLevel G n))

theorem fullAlgebraPoints_lower (n : ℕ) (x : Above (algebraMap R (B n)) φ) :
    (fullAlgebraPoints a b c i half smooth φ (n+1) (joinPoints φ (B n) (.of R (T n).Carrier) (.inl x))).val =
      (fullAlgebraPoints a b c i half smooth φ n x).val := by
  let e := Equiv.ofBijective _ (joinPoints_bijective φ (B n) (.of R (T n).Carrier))
  change ((splitLevel G n) ((Equiv.sumCongr _ _) (e.symm (e (.inl x))))).val = _
  rw [e.symm_apply_apply]
  rfl

theorem fullAlgebraPoints_primitive (n : ℕ) (x : (T n).Points φ) :
    (fullAlgebraPoints a b c i half smooth φ (n+1) (joinPoints φ (B n) (.of R (T n).Carrier) (.inr x))).val =
      (T n).point smooth φ x := by
  let e := Equiv.ofBijective _ (joinPoints_bijective φ (B n) (.of R (T n).Carrier))
  change ((splitLevel G n) ((Equiv.sumCongr _ _) (e.symm (e (.inr x))))).val = _
  rw [e.symm_apply_apply]
  rfl

end DimensionGrowth.EllipticHalving
