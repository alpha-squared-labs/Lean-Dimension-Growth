/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModuleTateLimit
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilScalarStalk

/-! The integral geometric representation of the actual finite module
sheaves. Its action at every precision is induced by the étale point
automorphism, and its Tate-module comparison is linear over ℤ₂. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry WeierstrassCurve Polynomial
open DimensionGrowth.EllipticArtinSchreier
open scoped Classical WeierstrassCurve DimensionGrowth.EllipticArtinSchreier
namespace DimensionGrowth.EllipticHalving

variable {L : Type} [Field L] [DecidableEq L] {V W : WeierstrassCurve L}

def equationTateEquiv (h : V = W) :
    twoAdicTate V.toAffine.Point ≃ₗ[ℤ_[2]] twoAdicTate W.toAffine.Point :=
  h ▸ LinearEquiv.refl _ _

theorem equationTateEquiv_level (h : V = W) (x : twoAdicTate V.toAffine.Point) (n : ℕ) :
    (equationTateEquiv h x).val n = onTorsionLinear (pointCongr h) n (x.val n) := by
  subst W
  rfl

end DimensionGrowth.EllipticHalving

namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticHalving
variable {k Q Ω : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] [Field Q] [Field Ω]
  [Algebra Q Ω] [IsSepClosed Ω] (m d e : k)
  (ι : k →+* Q) (t : Q) (f : Ring m d e →+* Q)
  (over : f.comp (algebraMap k[X] (Ring m d e)) = eval₂RingHom ι t)
local notation "V" => QuarticDoubleCover.curve (fixedSquareDoubleCover (ι m) (ι d) (ι e) t)
local notation "W" => equation m d e

abbrev fibreModuleSequence :=
  letI := ((algebraMap Q Ω).comp f).toAlgebra
  compatibleModuleStalks m d e Ω

local notation "T" => fibreModuleSequence (Ω := Ω) m d e f

def fibreModuleTate : T ≃ₗ[ℤ_[2]] twoAdicTate (V⁄Ω).toAffine.Point := by
  letI := ((algebraMap Q Ω).comp f).toAlgebra
  have h : W⁄Ω = V⁄Ω := ((W).map_map f (algebraMap Q Ω)).symm.trans
    (congrArg (fun E : WeierstrassCurve Q ↦ E.map (algebraMap Q Ω)) (fibre m d e ι t f over))
  exact (moduleTateStalk m d e Ω).trans (equationTateEquiv h)

theorem fibreModuleTate_level (x : T) (n : ℕ) :
    (fibreModuleTate m d e ι t f over x).val n = fibreModuleStalk m d e n ι t f over (x.val n) := by
  let := ((algebraMap Q Ω).comp f).toAlgebra
  have h : W⁄Ω = V⁄Ω := ((W).map_map f (algebraMap Q Ω)).symm.trans
    (congrArg (fun E : WeierstrassCurve Q ↦ E.map (algebraMap Q Ω)) (fibre m d e ι t f over))
  exact equationTateEquiv_level h (moduleTateStalk m d e Ω x) n

def moduleTateRepresentation : Representation ℤ_[2] (Gal(Ω/Q)) T :=
  (fibreModuleTate (Ω := Ω) m d e ι t f over).symm.conjRingEquiv.toMonoidHom.comp (pointTateAction V)

/-- At each level the representation acts by the stalk map of the
original sheaf at the given automorphism of the geometric point. -/
theorem moduleTateRepresentation_level (g : Gal(Ω/Q)) (x : T) (n : ℕ) :
    (moduleTateRepresentation m d e ι t f over g x).val n =
      (AffineEtaleStalk.pointMap f g).sheafFiber.app (torsionModuleSheaf m d e n) (x.val n) := by
  let e' := fibreModuleTate (Ω := Ω) m d e ι t f over
  let y := pointTateAction V g (e' x)
  apply (fibreModuleStalk m d e n ι t f over).injective
  change fibreModuleStalk m d e n ι t f over ((e'.symm y).val n) = _
  calc
    _ = (e' (e'.symm y)).val n := (fibreModuleTate_level m d e ι t f over (e'.symm y) n).symm
    _ = y.val n := congrArg (fun z ↦ z.val n) (e'.apply_symm_apply y)
    _ = torsionLevelAction V n g (fibreModuleStalk m d e n ι t f over (x.val n)) :=
      congrArg (torsionLevelAction V n g) (fibreModuleTate_level m d e ι t f over x n)
    _ = _ := (fibreModuleStalk_galois m d e n ι t f over g (x.val n)).symm

end DimensionGrowth.FixedSquareEllipticOpen
