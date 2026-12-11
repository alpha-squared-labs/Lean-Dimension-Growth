/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightBoundaryStalkInjection
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicExcisionCharpolyRoots
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicStalkSheafFiberLimit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CharpolyBlockRoots

/-! The Frobenius roots of the actual rational stalk under a levelwise
injection of its integral tower. Frobenius on the target may be raised to
the degree of a finite residue extension. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

private theorem root_of_integralInjection {ℓ : ℕ} [Fact ℓ.Prime]
    {A D : ModuleCat.{1} ℤ_[ℓ]} (a : A ⟶ A) (b : D ⟶ D) (j : A ⟶ D)
    (inj : Function.Injective j.hom) (d : ℕ) (hd : 0 < d)
    (comm : a ≫ j = j ≫ (End.of b ^ d).asHom)
    [Module.Finite ℚ_[ℓ] ((ModuleCat.extendScalars (algebraMap ℤ_[ℓ] ℚ_[ℓ])).obj A)]
    [Module.Finite ℚ_[ℓ] ((ModuleCat.extendScalars (algebraMap ℤ_[ℓ] ℚ_[ℓ])).obj D)]
    (ι : ℚ_[ℓ] →+* ℂ) {z : ℂ}
    (root : ((((ModuleCat.extendScalars (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map a).hom).charpoly.map ι).IsRoot z) :
    ∃ v : ℂ, ((((ModuleCat.extendScalars (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map b).hom).charpoly.map ι).IsRoot v ∧
      v ^ d = z := by
  let Q := ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  have : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
  have injQ : Function.Injective (Q.map j).hom := Module.Flat.lTensor_preserves_injective_linearMap j.hom inj
  have h := congrArg Q.map comm
  rw [Functor.map_comp,Functor.map_comp,functor_map_end_pow] at h
  apply exists_isRoot_charpoly_map_pow_eq ι (Q.map b).hom hd.ne'
  apply isRoot_charpoly_map_of_injective ι (j := (Q.map j).hom) _ injQ root
  intro x
  change (Q.map j).hom ((Q.map a).hom x) = _
  rw [← moduleCat_end_pow_hom (End.of (Q.map b))]
  exact ConcreteCategory.congr_hom h x

variable (B : BigEtaleSite.{0}) {X : B.Scheme} [IsNoetherian X.obj]
  {ℓ : ℕ} [Fact ℓ.Prime] (F : LAdicSheaf.{0,1} B X ℓ)
  (y : X.obj) [hfin : Finite (X.obj.residueField y)]
local notation "T" => LAdicSheaf.padicTower B X ℓ F
local notation "fiber" => (Scheme.pointSmallEtale (geometricPointAt X.obj y).hom).sheafFiber (A:=ModuleCat.{1} ℤ_[ℓ])

/-- An injection at every precision gives the root comparison for the
rational stalk of F, including when its integral stalk has torsion. -/
theorem exists_rationalStalkRoot_lift_to_tower {D : ℕᵒᵖ ⥤ ModuleCat.{1} ℤ_[ℓ]}
    (b : D ⟶ D) (e : (T) ⋙ (fiber) ⟶ D) (inj : ∀ n, Function.Injective (e.app n).hom)
    (d : ℕ) (hd : 0 < d) (comm : ∀ n, frobeniusStalk (ModuleCat.{1} ℤ_[ℓ]) X.obj y ((T).obj n) ≫ e.app n =
      e.app n ≫ (End.of (b.app n) ^ d).asHom)
    [hD : Module.Finite ℚ_[ℓ] ((rationalLim.{1} (ℓ := ℓ)).obj D)]
    (ι : ℚ_[ℓ] →+* ℂ) {z : ℂ} (root : ((LAdicSheaf.rationalStalkFrobenius B X ℓ F y hfin).charpoly.map ι).IsRoot z) :
    ∃ v : ℂ, (((rationalLim.{1} (ℓ := ℓ)).map b).hom.charpoly.map ι).IsRoot v ∧ v ^ d = z := by
  let a := Functor.whiskerLeft (T) (frobeniusStalkFunctor (ModuleCat.{1} ℤ_[ℓ]) X.obj y)
  have eqn : a ≫ e = e ≫ (End.of b ^ d).asHom := by
    apply NatTrans.ext
    funext n
    exact (comm n).trans (congrArg (e.app n ≫ ·)
      (functor_map_end_pow ((evaluation _ _).obj n) (End.of b) d).symm)
  have limits := congrArg (lim.map) eqn
  rw [Functor.map_comp,Functor.map_comp,functor_map_end_pow] at limits
  let s := geometricPointAt X.obj y
  let j := LAdicSheaf.stalkSheafFiberLimitMap s F
  let t := ModuleCat.ofHom (LAdicSheaf.stalkEnd B X ℓ F (frobeniusPointHom X.obj y))
  have eqStalk : t ≫ j = j ≫ limMap a :=
    LAdicSheaf.stalkSheafFiberLimitMap_stalkEnd s F (frobeniusPointHom X.obj y)
  have : ∀ n, Mono (e.app n) := fun n ↦ (ModuleCat.mono_iff_injective _).mpr (inj n)
  have injLim := (ModuleCat.mono_iff_injective (limMap e)).mp inferInstance
  have : Module.Finite ℚ_[ℓ] ((ModuleCat.extendScalars (algebraMap ℤ_[ℓ] ℚ_[ℓ])).obj
      (ModuleCat.of ℤ_[ℓ] (LAdicSheaf.stalk B X ℓ F s))) :=
    inferInstanceAs (Module.Finite ℚ_[ℓ] (LAdicSheaf.rationalStalkLeft B X ℓ F s))
  have : Module.Finite ℚ_[ℓ] ((ModuleCat.extendScalars (algebraMap ℤ_[ℓ] ℚ_[ℓ])).obj (limit D)) := hD
  exact root_of_integralInjection t (limMap b) (j ≫ limMap e)
    (injLim.comp (LAdicSheaf.injective_stalkSheafFiberLimitMap s F)) d hd
    (comm_comp_of_comm eqStalk limits) ι root

end DimensionGrowth.Deligne
