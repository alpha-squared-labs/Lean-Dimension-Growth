/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonFibreFrobenius
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveFibre
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleBaseChangedFrobenius

/-! Fixed closed points of the base change of the finite-field Frobenius
on the actual projective fibre, for all finite fields. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.Frobenius
namespace DimensionGrowth.Marmon
open EtaleSiteComparison
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] {n r : ℕ}
  (fs : Fin r → Poly k n) (ds : Fin r → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
local notation "K" => Alg k
local notation "fsK" => (fun i ↦ geometric (fs i))
local notation "degrees" => (fun i ↦ (hom i).map (algebraMap k (K)))
local notation "I" => equationsIdeal (K) (fsK) ds (degrees)
local notation "Q" => Katz.quotientPieces (I)
local notation "π" => fibreBaseProjection (S := K) fs ds hom
local notation "b" => projectiveProjection (K) (fsK) ds (degrees)
local notation "sq" => fibreBaseProjection_isPullback (S := K) fs ds hom

/-- Coefficient conjugation fixes the arithmetic projection and acts on
the scalar projection by the inverse automorphism. -/
theorem fibreConjugation_eq_baseChangedConstantMap (σ : (K) ≃ₐ[k] (K)) :
    fibreConjugation fs ds hom σ = baseChangedConstantMap (sq) σ.symm := by
  apply (sq).hom_ext
  · rw [baseChangedConstantMap, IsPullback.lift_fst]
    let g := fibreCoefficientMap (S := K) fs ds hom
    let c := conjugateFibreRing fs ds hom σ.symm
    have same : c.comp g = g := by
      apply GradedRingHom.ext
      intro z
      obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
      change c (g (Ideal.Quotient.mk _ f)) = g (Ideal.Quotient.mk _ f)
      rw [show g (Ideal.Quotient.mk _ f) = _ from fibreCoefficientMap_mk (S := K) fs ds hom f]
      change Ideal.Quotient.mk (I).toIdeal
        (MvPolynomial.map σ.symm.toRingHom (MvPolynomial.map (algebraMap k (K)) f)) = _
      rw [MvPolynomial.map_map,show σ.symm.toRingHom.comp (algebraMap k (K)) = algebraMap k (K)
        from RingHom.ext σ.symm.commutes]
      rfl
    unfold fibreConjugation fibreBaseProjection
    rw [← Proj.map_comp]
    congr 1
  · rw [baseChangedConstantMap, IsPullback.lift_snd]
    unfold fibreConjugation projectiveProjection
    erw [Proj.map_toSpecZero_assoc]
    rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    ext s
    change Ideal.Quotient.mk (I).toIdeal (MvPolynomial.map σ.symm.toRingHom (MvPolynomial.C s)) =
      Ideal.Quotient.mk (I).toIdeal (MvPolynomial.C (σ.symm s))
    rw [MvPolynomial.map_C]
    rfl

variable [Fintype k]
local notation "σq" => FiniteField.frobeniusAlgEquivOfAlgebraic k (K)

/-- Equality on all underlying points. The absolute Frobenius factor
is retained in the factorization of scheme morphisms. -/
theorem geometricFibreFrobenius_apply (p e : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^e) (x : AlgebraicGeometry.Proj (Q)) :
    baseChangedGeometricFrobenius (sq) p e card x = fibreConjugation fs ds hom (σq) x := by
  have : CharP (K) p := charP_of_injective_algebraMap (algebraMap k (K)).injective p
  rw [baseChangedGeometricFrobenius_eq (sq) p e card (σq) (fun _ ↦ rfl),
    ← fibreConjugation_eq_baseChangedConstantMap]
  let T := AlgebraicGeometry.Proj (Q)
  let hT := isInCharacteristic_of_over (p := p) (Over.mk ((π) ≫ projectiveProjection k fs ds hom))
  let y := fibreConjugation fs ds hom (σq) x
  change (absoluteFrobeniusPow T p hT e).base y = y
  clear card
  induction e with
  | zero => rfl
  | succ e ih => exact ih

/-- The induced functors on étale neighbourhoods agree canonically. -/
def geometricFibreFrobeniusSiteIso (p e : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^e) :
    Stacks.EtaleCohomology.smallEtaleBaseChange (baseChangedGeometricFrobenius (sq) p e card) ≅
      Stacks.EtaleCohomology.smallEtaleBaseChange (fibreConjugation fs ds hom (σq)) := by
  have : CharP (K) p := charP_of_injective_algebraMap (algebraMap k (K)).injective p
  rw [fibreConjugation_eq_baseChangedConstantMap]
  exact baseChangedGeometricFrobeniusSiteIso (sq) p e card (σq) (fun _ ↦ rfl)

/-- Closed points fixed by the geometric Frobenius over the algebraic
closure, counted on the base change of the original projective scheme. -/
def geometricFibreFixedPoints (p e : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^e) :
    Set (closedPoints (AlgebraicGeometry.Proj (Q))) :=
  {x | baseChangedGeometricFrobenius (sq) p e card x.val = x.val}

theorem geometricFibreFixedPoints_count (p e : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^e) :
    (geometricFibreFixedPoints fs ds hom p e card).ncard = (projectiveLocus fs).ncard := by
  have eqn : geometricFibreFixedPoints fs ds hom p e card = fixedFibrePoints fs ds hom := by
    ext x
    exact (congrArg (· = x.val) (geometricFibreFrobenius_apply fs ds hom p e card x.val)).to_iff
  rw [eqn, fixedFibrePoints_count]

end DimensionGrowth.Marmon
