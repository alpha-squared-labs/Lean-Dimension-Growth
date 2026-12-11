/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Restriction in one direction and extension in the other direction of
a pushout square of commutative coefficient rings commute on modules. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    (p : R →+* A) (i : R →+* S) (q : S →+* B) (j : A →+* B)
    (push : IsPushout (CommRingCat.ofHom p) (CommRingCat.ofHom i) (CommRingCat.ofHom j) (CommRingCat.ofHom q))
local notation "res" f:arg => ModuleCat.restrictScalars.{1} f
local notation "ind" f:arg => ModuleCat.extendScalars.{0,0,1} f

/-- On a pushout square, the mixed change of module coefficients is
naturally isomorphic by associativity and cancellation of base change. -/
def pushoutModuleScalarIso : (res p) ⋙ (ind i) ≅ (ind j) ⋙ (res q) := by
  letI := p.toAlgebra
  letI := i.toAlgebra
  letI := j.toAlgebra
  letI := q.toAlgebra
  letI := (j.comp p).toAlgebra
  haveI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun x ↦ congrArg (fun h ↦ (CommRingCat.Hom.hom h) x) push.w
  haveI : Algebra.IsPushout R S A B := CommRingCat.isPushout_iff_isPushout.mp push.flip
  let e (M : ModuleCat.{1} A) : ((ind i).obj ((res p).obj M)) ≅ (res q).obj ((ind j).obj M) := by
    letI : Module R M := Module.compHom M p
    haveI : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    exact (Algebra.IsPushout.cancelBaseChange R S A B M).symm.toModuleIso
  refine NatIso.ofComponents e ?_
  intro M N f
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  let : Module R M := Module.compHom M p
  let : Module R N := Module.compHom N p
  have : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R A N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  change (Algebra.IsPushout.cancelBaseChange R S A B N).symm ((1:S) ⊗ₜ[R] f x) =
    (ind j).map f ((Algebra.IsPushout.cancelBaseChange R S A B M).symm ((1:S) ⊗ₜ[R] (x:M)))
  simp only [Algebra.IsPushout.cancelBaseChange_symm_tmul]
  rfl

end DimensionGrowth.Fourier
