/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticFullTorsionAlgebra

/-! Functoriality in the field of the entire finite torsion algebra.
The group on its points is the elliptic group of the same Weierstrass
equation over every field extension of the ring of definition. -/

@[expose] public noncomputable section
open WeierstrassCurve
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open DimensionGrowth.EllipticArtinSchreier (TwoLevel)
open scoped Classical WeierstrassCurve
namespace DimensionGrowth.EllipticHalving

variable {R : Type} [CommRing R] [Nontrivial R] (a b c i : R) (half : 2*i = 1)
  (smooth : (curve a b c).IsElliptic)
local notation "B" => fullAlgebra a b c i half smooth
local notation "T" => tower a b c i half smooth
local notation "W" => curve a b c
variable (L : Type) [Field L] [Algebra R L] [DecidableEq L] [NeZero (2:L)]

def algebraPointsOver (C : CommAlgCat.{0} R) :
    (C →ₐ[R] L) ≃ Above (algebraMap R C) (algebraMap R L) where
  toFun x := ⟨x.toRingHom,x.comp_algebraMap⟩
  invFun x := { __ := x.val, commutes' := DFunLike.congr_fun x.property }
  left_inv _ := rfl
  right_inv _ := rfl

omit [Nontrivial R] [DecidableEq L] [NeZero (2:L)] in
theorem fieldModel : curve (algebraMap R L a) (algebraMap R L b) (algebraMap R L c) = W⁄L :=
  (map_curve (algebraMap R L) a b c).symm

def fieldLayer (n : ℕ) : (B n →ₐ[R] L) ≃ TwoLevel (W⁄L).toAffine.Point n :=
  (algebraPointsOver L (B n)).trans ((fullAlgebraPoints a b c i half smooth (algebraMap R L) n).trans
    (onTorsion (pointCongr (fieldModel a b c L)) n))

theorem fieldLayer_lower (n : ℕ) (x : B n →ₐ[R] L) :
    (fieldLayer a b c i half smooth L (n+1) (x.comp (AlgHom.fst R (B n) (T n).Carrier))).val =
      (fieldLayer a b c i half smooth L n x).val :=
  congrArg (pointCongr (fieldModel a b c L))
    (fullAlgebraPoints_lower a b c i half smooth (algebraMap R L) n (algebraPointsOver L (B n) x))

theorem fieldLayer_primitive (n : ℕ) (x : (T n).Carrier →ₐ[R] L) :
    (fieldLayer a b c i half smooth L (n+1) (x.comp (AlgHom.snd R (B n) (T n).Carrier))).val =
      pointCongr (fieldModel a b c L)
        ((T n).point smooth (algebraMap R L) ⟨x.toRingHom,x.comp_algebraMap⟩) :=
  congrArg (pointCongr (fieldModel a b c L))
    (fullAlgebraPoints_primitive a b c i half smooth (algebraMap R L) n ⟨x.toRingHom,x.comp_algebraMap⟩)

omit [Nontrivial R] in
theorem domainProduct_cases (D : Type) [CommRing D] [IsDomain D] [Algebra R D] {A C : Type} [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]
    (x : (A × C) →ₐ[R] D) : (∃ y : A →ₐ[R] D, x = y.comp (AlgHom.fst R A C)) ∨
      ∃ z : C →ₐ[R] D, x = z.comp (AlgHom.snd R A C) := by
  rcases x.toRingHom.exists_eq_comp_fst_or_snd with ⟨u,hu⟩ | ⟨v,hv⟩
  · refine .inl ⟨{ __ := u, commutes' := fun r ↦ ?_ }, AlgHom.ext (fun z ↦ RingHom.congr_fun hu z)⟩
    exact (DFunLike.congr_fun hu (algebraMap R (A × C) r)).symm.trans (x.commutes r)
  · refine .inr ⟨{ __ := v, commutes' := fun r ↦ ?_ }, AlgHom.ext (fun z ↦ RingHom.congr_fun hv z)⟩
    exact (DFunLike.congr_fun hv (algebraMap R (A × C) r)).symm.trans (x.commutes r)

variable {L} {M : Type} [Field M] [Algebra R M] [DecidableEq M] [NeZero (2:M)]

/-- This is natural for arbitrary field embeddings over the base.
In particular the addition transported from the elliptic group is natural. -/
theorem fieldLayer_natural (g : L →ₐ[R] M) (n : ℕ) (x : B n →ₐ[R] L) :
    (fieldLayer a b c i half smooth M n (g.comp x)).val =
      Affine.Point.map (W' := W) g (fieldLayer a b c i half smooth L n x).val := by
  induction n with
  | zero =>
    change pointCongr _ 0 = Affine.Point.map (W' := W) g (pointCongr _ 0)
    simp only [map_zero]
  | succ n ih =>
    rcases domainProduct_cases L (A := B n) (C := (T n).Carrier) x with ⟨y,rfl⟩ | ⟨z,rfl⟩
    · exact (fieldLayer_lower a b c i half smooth M n (g.comp y)).trans ((ih y).trans
        (congrArg (Affine.Point.map (W' := W) g) (fieldLayer_lower a b c i half smooth L n y)).symm)
    · refine (fieldLayer_primitive a b c i half smooth M n (g.comp z)).trans (Eq.trans ?_
        (congrArg (Affine.Point.map (W' := W) g) (fieldLayer_primitive a b c i half smooth L n z)).symm)
      change pointCongr _ (Affine.Point.some _ _ _) = Affine.Point.map (W' := W) g (pointCongr _ (Affine.Point.some _ _ _))
      rw [pointCongr_some,pointCongr_some,Affine.Point.map_some]
      rfl

end DimensionGrowth.EllipticHalving
