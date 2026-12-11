/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionFieldFunctor

/-! The transition on the full represented torsion layer agrees with
multiplication by two over every field. On the newest component it
forgets the tangent slope. On the earlier components it is the
previous transition followed by inclusion in the lower component. -/

@[expose] public noncomputable section
open WeierstrassCurve
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open DimensionGrowth.EllipticArtinSchreier (TwoLevel doubleAdd)
open scoped Classical WeierstrassCurve
namespace DimensionGrowth.EllipticHalving

variable {R : Type} [CommRing R] [Nontrivial R]
  (a b c i : R) (half : 2*i=1) (smooth : (curve a b c).IsElliptic)
local notation "B" => fullAlgebra a b c i half smooth
local notation "T" => tower a b c i half smooth
local notation "E" => fieldLayer a b c i half smooth
local notation "W" => curve a b c

def fullTransitionAlgebra : (n : ℕ) → B n →ₐ[R] B (n+1)
  | 0 => Algebra.ofId R (B 1)
  | n+1 => ((fullTransitionAlgebra n).comp (AlgHom.fst R (B n) (T n).Carrier)).prod
      ((transitionAlgebra a b c i half smooth n).comp (AlgHom.snd R (B n) (T n).Carrier))

local notation "δ" => fullTransitionAlgebra a b c i half smooth
variable (L : Type) [Field L] [Algebra R L] [DecidableEq L] [NeZero (2:L)]

/-- The original transition is the elliptic doubling map, independently
of the order of the point or the residue field. -/
theorem fieldLayer_transition (n : ℕ) (x : B (n+1) →ₐ[R] L) :
    E L n (x.comp (δ n)) = doubleAdd _ n (E L (n+1) x) := by
  apply Subtype.ext
  change (E L n (x.comp (δ n))).val = (2:ℕ) • (E L (n+1) x).val
  induction n with
  | zero =>
    have zero : (E L 0 (x.comp (δ 0))).val = 0 := by
      change pointCongr (fieldModel a b c L) 0 = 0
      exact map_zero _
    rw [zero]
    exact (AddSubgroup.torsionBy.nsmul_iff.mp (E L 1 x).property).symm
  | succ n ih =>
    rcases domainProduct_cases L (A := B (n+1)) (C := (T (n+1)).Carrier) x with ⟨u,rfl⟩ | ⟨v,rfl⟩
    · exact (fieldLayer_lower a b c i half smooth L n (u.comp (δ n))).trans
        ((ih u).trans (congrArg ((2:ℕ) • ·) (fieldLayer_lower a b c i half smooth L (n+1) u).symm))
    · let v' := v.comp (transitionAlgebra a b c i half smooth n)
      refine (fieldLayer_primitive a b c i half smooth L n v').trans (Eq.trans ?_
        (congrArg ((2:ℕ) • ·) (fieldLayer_primitive a b c i half smooth L (n+1) v)).symm)
      rw [← map_nsmul]
      apply congrArg (pointCongr (fieldModel a b c L))
      exact (previous_doubles smooth (algebraMap R L) i half (T n) ⟨v.toRingHom,v.comp_algebraMap⟩).symm

end DimensionGrowth.EllipticHalving
