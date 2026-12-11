/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioArtinSchreierDeck
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleSheaf

/-! The inverse translation character of the actual affine finite étale fibre
functor, with its comparison on generic field automorphisms. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.PreGaloisCategory CommAlgCat
namespace DimensionGrowth.ArtinSchreierTwist

set_option quotPrecheck false
variable {k A Ω : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A]
  [Algebra k A] [Field Ω] [Algebra k Ω] [Algebra A Ω] [IsScalarTower k A Ω]

/-- The finite étale algebra of the given phase over the whole affine. -/
abbrev affinePhaseAlgebra (k : Type) [Field k] [Fintype k] [Algebra k A] (r : A) :
    FiniteEtale.{0} A :=
  let et := finiteEtale_fibre k A r
  letI : Algebra.Etale A (Cover k r) := et.1
  letI : Module.Finite A (Cover k r) := Module.Finite.of_basis et.2.some
  FiniteEtale.of A (Cover k r)

variable (k Ω) (r : A)
local notation "B" => affinePhaseAlgebra k r
local notation "F" => FiniteEtale.fiber.{0} A Ω
local notation "P" => Cover k r →ₐ[A] Ω

/-- Every separably closed geometric point supplies a lift of the phase
cover, with its prescribed base map. -/
def affinePhaseLift [IsSepClosed Ω] : P :=
  let v := (point_translations k r (algebraMap A Ω)).1.some
  { v.val with commutes' := fun a ↦ DFunLike.congr_fun v.property a }

def affinePhaseRoot (x : P) : Fibre k (algebraMap A Ω r) :=
  ⟨x (generator k r),by
    rw [←map_pow,←map_sub,generator_equation]
    exact x.commutes r⟩

private def affinePhaseDeck (a : k) : (B) ⟶ (B) :=
  letI : Algebra.Etale A (Cover k r) := (finiteEtale_fibre k A r).1
  letI : Module.Finite A (Cover k r) := Module.Finite.of_basis (finiteEtale_fibre k A r).2.some
  FiniteEtale.ofHom ({ (deck k r a).val with commutes' := fun c ↦ DFunLike.congr_fun (deck k r a).property c } :
    Cover k r →ₐ[A] Cover k r)

private theorem affinePhaseRoot_shift (x : P) (a : k) :
    affinePhaseRoot k Ω r ((F).map (affinePhaseDeck k r a).op x)=shift (affinePhaseRoot k Ω r x) a := by
  apply Subtype.ext
  change x ((deck k r a).val (generator k r))=x (generator k r)+algebraMap k Ω a
  rw [deck_generator,map_add,IsScalarTower.algebraMap_apply k A (Cover k r),x.commutes,
    ←IsScalarTower.algebraMap_apply]

omit [Field k] [Nontrivial A] [Algebra k A] [Algebra k Ω] [IsScalarTower k A Ω] in
private theorem affinePhaseRoot_injective :
    Function.Injective (affinePhaseRoot k Ω r) := by
  intro x y eq
  apply AdjoinRoot.algHom_ext
  exact congrArg Subtype.val eq

/-- Translation coordinate of the action of every affine geometric fibre
automorphism on this particular finite étale phase cover. -/
def affinePhaseTranslation (o : P) : Aut (F) →* Multiplicative k where
  toFun g := .ofAdd (coordinate (affinePhaseRoot k Ω r o) (affinePhaseRoot k Ω r (g.asIso.hom.app (.op (B)) o)))
  map_one' := congrArg Multiplicative.ofAdd (coordinate_self (affinePhaseRoot k Ω r o))
  map_mul' g h := by
    apply congrArg Multiplicative.ofAdd
    let t := coordinate (affinePhaseRoot k Ω r o) (affinePhaseRoot k Ω r (h.asIso.hom.app (.op (B)) o))
    have shift_o : h.asIso.hom.app (.op (B)) o = (F).map (affinePhaseDeck k r t).op o := by
      apply affinePhaseRoot_injective k Ω r
      rw [affinePhaseRoot_shift]
      exact Subtype.ext (coordinate_spec _ _)
    simp only [Aut.mul_asIso,Iso.trans_hom,NatTrans.comp_app]
    change coordinate _ (affinePhaseRoot k Ω r (g.asIso.hom.app (.op (B)) (h.asIso.hom.app (.op (B)) o)))=_+t
    have commute := NatTrans.naturality_apply g.asIso.hom (affinePhaseDeck k r t).op
      (show (F).obj (.op (B)) from o)
    rw [shift_o,commute]
    exact (congrArg (coordinate (affinePhaseRoot k Ω r o))
      (affinePhaseRoot_shift k Ω r (g.asIso.hom.app (.op (B)) o) t)).trans (coordinate_shift _ _ t)

def affinePhaseCharacter {C : Type*} [CommMonoid C] (o : P) (ψ : AddChar k C) :
    Aut (F) →* Cˣ :=
  (ψ.toMonoidHom.toHomUnits.comp (affinePhaseTranslation k Ω r o))⁻¹

/-- Continuity follows from evaluation on this single finite geometric fibre. -/
theorem affinePhaseCharacter_continuous {C : Type*} [CommMonoid C] [TopologicalSpace Cˣ]
    (o : P) (ψ : AddChar k C) : Continuous (affinePhaseCharacter k Ω r o ψ) := by
  let ev (g : Aut (F)) : (F).obj (.op (B)) := g • (show (F).obj (.op (B)) from o)
  have ce : Continuous ev := continuous_id.smul continuous_const
  let read (x : (F).obj (.op (B))) : Cˣ :=
    (ψ.toMonoidHom.toHomUnits (.ofAdd (coordinate (affinePhaseRoot k Ω r o) (affinePhaseRoot k Ω r x))))⁻¹
  exact (continuous_of_discreteTopology (f:=read)).comp ce

variable {E : Type} [Field E] [Algebra A E] [Algebra k E] [Algebra E Ω]
  [IsScalarTower A E Ω] [IsScalarTower k E Ω]

/-- The affine finite étale character gives the original coefficient character
on the restriction of every genuine generic Galois element. -/
theorem affinePhaseCharacter_postcomp {C : Type*} [CommMonoid C] (o : P) (ψ : AddChar k C)
    (g : Gal(Ω/E)) :
    affinePhaseCharacter k Ω r o ψ (finiteEtale_fiberPostcomp A Ω (g.restrictScalars A)) =
      character ψ (r:=algebraMap A E r) (u:= (affinePhaseRoot k Ω r o).val)
        (by rw [←IsScalarTower.algebraMap_apply];exact (affinePhaseRoot k Ω r o).property) g := by
  let rt := (affinePhaseRoot k Ω r o)
  have tr : (affinePhaseTranslation k Ω r o (finiteEtale_fiberPostcomp A Ω (g.restrictScalars A))).toAdd =
      (translation (r:=algebraMap A E r) (u:=rt.val)
        (by rw [←IsScalarTower.algebraMap_apply];exact rt.property) g).toAdd := by
    apply (algebraMap k Ω).injective
    rw [translation_spec]
    have spec := coordinate_spec rt
      (affinePhaseRoot k Ω r ((finiteEtale_fiberPostcomp A Ω (g.restrictScalars A)).asIso.hom.app (.op (B)) o))
    apply eq_sub_of_add_eq'
    change rt.val+algebraMap k Ω (coordinate rt (affinePhaseRoot k Ω r _))=g rt.val
    refine spec.symm.trans ?_
    rw [finiteEtale_fiberPostcomp_apply A Ω (g.restrictScalars A) (.op (B)) o]
    rfl
  exact congrArg (fun x : k ↦ (ψ.toMonoidHom.toHomUnits (.ofAdd x))⁻¹) tr

end DimensionGrowth.ArtinSchreierTwist
