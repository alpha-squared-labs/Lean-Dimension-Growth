/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModuleTateGalois
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTwistedDualStalk
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleSemilinearBaseChange

/-! Reduction of the two arguments in the twisted dual at a smooth
field-valued parameter. The torsion transition is doubling on that
specialized curve, and evaluation at one root of the additive cover
identifies the character transition with coefficient reduction. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial WeierstrassCurve
open scoped Classical WeierstrassCurve DimensionGrowth.EllipticArtinSchreier
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients

variable {K F Ω : Type} [Field K] [NeZero (2:K)] [NeZero (3:K)] [Field F]
  [Field Ω] [Algebra F Ω] [IsSepClosed Ω] (m d e : K) (n : ℕ)
  (ι : K →+* F) (t : F) (f : FixedSquareEllipticOpen.Ring m d e →+* F)
  (over : f.comp (algebraMap K[X] (FixedSquareEllipticOpen.Ring m d e)) = eval₂RingHom ι t)
local notation "Φ" => AffineEtaleStalk.geometricPoint (Ω := Ω) f
local notation "T" j => torsionModuleSheaf m d e j
local notation "p" j => fibreModuleStalk (L := Ω) m d e j ι t f over
local notation "V" => QuarticDoubleCover.curve (fixedSquareDoubleCover (ι m) (ι d) (ι e) t)

/-- Specializing the change of precision on the original module sheaf
keeps the field of the parameter and doubles on its original curve. -/
theorem fibreModuleStalk_reduction (x : EtaleLinearHom.fibre (Φ) (T (n+1))) :
    (p n) (semilinearStalkMap (EllipticHalving.levelReduction n)
      (torsionModuleReduction m d e n) (Φ) x) =
      doubleAdd (V⁄Ω).toAffine.Point n ((p (n+1)) x) := by
  let := ((algebraMap F Ω).comp f).toAlgebra
  obtain ⟨a,ha⟩ := moduleStalk_projection_onto m d e Ω (n+1) x
  let v := fibreModuleTate (Ω := Ω) m d e ι t f over a
  let l := stalkReduction m d e n Ω
  have h : l x = a.val n := (congrArg (fun z ↦ l z) ha.symm).trans (a.property n)
  calc
    _ = (p n) (a.val n) := congrArg (p n) h
    _ = v.val n := (fibreModuleTate_level m d e ι t f over a n).symm
    _ = doubleAdd _ n (v.val (n+1)) := (v.property n).symm
    _ = _ := congrArg (doubleAdd _ n) ((fibreModuleTate_level m d e ι t f over a (n+1)).trans
      (congrArg (p (n+1)) ha))

variable {k : Type} [Field k] [Fintype k] [Algebra k K] [Algebra K F] [Algebra k F]
  [IsScalarTower k K F] [Algebra k Ω] [IsScalarTower k F Ω]
local notation "r" => parameter m d e
local notation "et" => parameterCover_etale_over k m d e
local notation "L" j => levelSheaf (k := k) r et j

abbrev pencilCharacterReduction :=
  changeCharacterSheaf (reduce k n.le_succ) r et _ _ (change_universal k _)

theorem finiteLineEvaluation_reduction
    (over' : f.comp (algebraMap K[X] (FixedSquareEllipticOpen.Ring m d e)) = eval₂RingHom (algebraMap K F) t)
    {z : Ω} (root : z ^ Fintype.card k - z = algebraMap F Ω t)
    (x : EtaleLinearHom.fibre (Φ) (L (n+1))) :
    finiteLineEvaluation m d e n t f over' root
      (semilinearStalkMap (reduce k n.le_succ) (pencilCharacterReduction (k := k) m d e n) (Φ) x) =
      reduce k n.le_succ (finiteLineEvaluation m d e (n+1) t f over' root x) := by
  have param := characterCover_parameter m d e t f over'
  subst t
  exact transition_evaluate r et ((algebraMap F Ω).comp f) (geometricBase_compatible f
    (evalOriginalConstants (k := k) m d e _ f over')) n.le_succ ⟨z,root⟩ x

end DimensionGrowth.FixedSquareEllipticOpen
