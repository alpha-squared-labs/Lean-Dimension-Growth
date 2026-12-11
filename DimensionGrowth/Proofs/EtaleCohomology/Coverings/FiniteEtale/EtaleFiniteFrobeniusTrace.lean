/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactCoverTopTrace
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierStalkAction
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleStalkFrobeniusPowers
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Trace

/-! The finite étale permutation coefficients in the trace formula.
The geometric Frobenius operator on the stalk is induced by its action
on the geometric lifts. Its trace counts rational lifts of the
original finite étale algebra, also over nonprime finite fields. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Classical
namespace DimensionGrowth.EtaleFiniteTrace
open AffineEtaleStalk EtaleCompactSections ArtinSchreierTwist

variable (Λ : Type) [Field Λ] {S : Scheme.{0}} (V : S.Etale) (P : S.smallEtaleTopology.Point)

def freeStalk : P.sheafFiber.obj (coverPermutationSheaf Λ V) ≅ (ModuleCat.free Λ).obj (P.fiber.obj V) :=
  (P.presheafToSheafCompSheafFiberIso _).app ((freeSections Λ S).obj V) ≪≫ (freeFibre Λ S P).app V

theorem freeStalk_action (u : P ⟶ P) :
    u.sheafFiber.app (coverPermutationSheaf Λ V) ≫ (freeStalk Λ V P).hom =
      (freeStalk Λ V P).hom ≫ (ModuleCat.free Λ).map (u.hom.app V) := by
  let Q := (freeSections Λ S).obj V
  let a := (P.presheafToSheafCompSheafFiberIso (ModuleCat Λ)).hom.app Q
  let b := (freeFibre Λ S P).hom.app V
  change _ ≫ a ≫ b = (a ≫ b) ≫ _
  rw [←Category.assoc,show u.sheafFiber.app _ ≫ a = _ from sheafifyFibre_pointMap u Q,
    Category.assoc,show u.presheafFiber.app Q ≫ b = _ from freeFibre_pointMap Λ u V,Category.assoc]

/-- Counting fixed sheets in the geometric basis of the actual stalk. -/
theorem trace_fixed_sheets [Finite (P.fiber.obj V)] (u : P ⟶ P) :
    LinearMap.trace Λ _ (u.sheafFiber.app (coverPermutationSheaf Λ V)).hom =
      (Nat.card {x : P.fiber.obj V // u.hom.app V x = x} : Λ) := by
  classical
  let I := P.fiber.obj V
  let e := (freeStalk Λ V P).toLinearEquiv
  let f := (u.sheafFiber.app (coverPermutationSheaf Λ V)).hom
  let g := (ModuleCat.free Λ).map (u.hom.app V)
  have eq : e.conj f = g.hom := by
    ext x
    obtain ⟨x,rfl⟩ := e.surjective x
    exact (congrArg (fun v ↦ e (f v)) (e.symm_apply_apply x)).trans
      (ConcreteCategory.congr_hom (freeStalk_action Λ V P u) x)
  let _ := Fintype.ofFinite I
  let b : Module.Basis I Λ ((ModuleCat.free Λ).obj (P.fiber.obj V)) := Finsupp.basisSingleOne
  rw [←LinearMap.trace_conj' f e,eq]
  refine (LinearMap.trace_eq_matrix_trace Λ b g.hom).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  have diag (i : I) : b.repr (g (b i)) i = if u.hom.app V i = i then 1 else 0 := by
    change b.repr ((ModuleCat.free Λ).map (u.hom.app V) (ModuleCat.freeMk i)) i = _
    rw [ModuleCat.free_map_apply]
    exact Finsupp.single_apply
  simp_rw [diag]
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1

variable {F Ω B : Type} [Field F] [Fintype F] [CommRing B] [Algebra F B]
  [Field Ω] [IsSepClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] (et : Algebra.Etale F B)
local notation "Φ" => geometricPoint (Ω:=Ω) (RingHom.id F)
local notation "X" => siteObject F B et
local notation "Fr" => (FiniteField.frobeniusAlgEquivOfAlgebraic F Ω)⁻¹

def liftsEquiv : (Φ).fiber.obj X ≃ (B →ₐ[F] Ω) :=
  (AffineEtaleStalk.geometricPointsEquiv F B et ((algebraMap F Ω).comp (RingHom.id F))).trans {
    toFun := fun h ↦ { toRingHom := h.val, commutes' := fun c ↦ DFunLike.congr_fun h.property c }
    invFun := fun h ↦ ⟨h.toRingHom,RingHom.ext h.commutes⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

omit [Fintype F] [Algebra.IsAlgebraic F Ω] in
theorem liftsEquiv_action (g : Gal(Ω/F)) (x : (Φ).fiber.obj X) (b : B) :
    liftsEquiv et ((pointMap (RingHom.id F) g).hom.app X x) b = g (liftsEquiv et x b) :=
  DFunLike.congr_fun (geometricPointsEquiv_galois (RingHom.id F) g B et x) b

/-- Descent of Frobenius-fixed algebra maps to the finite ground field. -/
def fixedAlgebraMaps : (B →ₐ[F] F) ≃ {a : B →ₐ[F] Ω // ∀ b, (Fr) (a b) = a b} := by
  let j := Algebra.ofId F Ω
  let incl (h : B →ₐ[F] F) : {a : B →ₐ[F] Ω // ∀ b, (Fr) (a b) = a b} :=
    ⟨j.comp h,fun b ↦ (Fr).commutes (h b)⟩
  apply Equiv.ofBijective incl
  constructor
  · intro h l eq
    exact (AlgHom.cancel_left j.injective).mp (congrArg Subtype.val eq)
  · rintro ⟨a,fixed⟩
    have image (b : B) : a b ∈ j.range := by
      apply (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mp
      exact (FiniteField.frobeniusAlgEquivOfAlgebraic F Ω).toEquiv.eq_symm_apply.mp (fixed b).symm
    let eF := AlgEquiv.ofInjective j j.injective
    let l := eF.symm.toAlgHom.comp (a.codRestrict j.range image)
    exact ⟨l,Subtype.ext (AlgHom.ext fun b ↦ congrArg Subtype.val (eF.apply_symm_apply ⟨a b,image b⟩))⟩

/-- The fixed geometric sheets are exactly the rational points of Spec B. -/
def rationalEquiv : (B →ₐ[F] F) ≃ {x : (Φ).fiber.obj X // (pointMap (RingHom.id F) Fr).hom.app X x = x} := by
  apply (fixedAlgebraMaps (Ω:=Ω)).trans
  symm
  apply (liftsEquiv et).subtypeEquiv
  intro x
  constructor
  · intro h b
    exact (liftsEquiv_action et Fr x b).symm.trans (by rw [h])
  · intro h
    apply (liftsEquiv et).injective
    exact AlgHom.ext fun b ↦ (liftsEquiv_action et Fr x b).trans (h b)

/-- Finite étale trace formula for the permutation sheaf. In particular
it applies after base change to any finite extension of a finite field. -/
theorem trace_rational_points [Module.Finite F B] :
    LinearMap.trace Λ _ (((pointMap (RingHom.id F) Fr).sheafFiber.app (coverPermutationSheaf Λ X)).hom) =
      (Nat.card (B →ₐ[F] F) : Λ) := by
  have : Finite ((Φ).fiber.obj X) := Finite.of_equiv _ (liftsEquiv (Ω:=Ω) et).symm
  rw [trace_fixed_sheets]
  exact congrArg (fun n : ℕ ↦ (n : Λ)) (Nat.card_congr (rationalEquiv (Ω:=Ω) et)).symm

end DimensionGrowth.EtaleFiniteTrace
