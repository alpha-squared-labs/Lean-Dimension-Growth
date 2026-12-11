/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisCechGroupSheets
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-! Evaluation on deck-translated tuples identifies each Čech cochain group
with the equivariant homomorphisms from the homogeneous standard resolution. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.CategoryTheory
namespace DimensionGrowth.EtaleField
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
local notation "S" => Spec (CommRingCat.of K)
local notation "T" => galoisObject K L
local notation "G" => L ≃ₐ[K] L
local notation "A" => Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ
local notation "F" => (etaleUnits S).obj
local notation "C" => (cechComplexFunctor (fun _ : Unit ↦ T)).obj F
local notation "P" => Rep.standardComplex ℤ (L ≃ₐ[K] L)

/-- A tuple of indices of a one-chart cover has a unique value. -/
def galoisCechComponent (n : ℕ) : (C).X n ≅ (F).obj (op (∏ᶜ fun _ : Fin (n+1) ↦ T)) where
  hom := Pi.π _ (fun _ ↦ ())
  inv := Pi.lift fun _ ↦ 𝟙 _
  hom_inv_id := by
    apply Pi.hom_ext
    intro j
    change Fin (n+1) → Unit at j
    have h : j = fun _ ↦ () := Subsingleton.elim _ _
    subst j
    simp
  inv_hom_id := Pi.lift_comp_π _ _

/-- Evaluation on every homogeneous tuple, in the usual left Galois module. -/
def galoisCechValue (n : ℕ) (g : Fin (n+1) → G) : (C).X n →+ A :=
  (unitsOnCover K L).toAddMonoidHom.comp <|
    ((F).map (galoisCechSheet K L g).op).hom.comp (galoisCechComponent K L n).hom.hom

theorem galoisCechValue_translate (n : ℕ) (z : (C).X n) (g : Fin (n+1) → G) (h : G) :
    galoisCechValue K L n (h • g) z = (A).ρ h (galoisCechValue K L n g z) := by
  let v := (F).map (galoisCechSheet K L g).op ((galoisCechComponent K L n).hom z)
  let u := (unitsOnCover K L v).toMul
  change unitsOnCover K L ((F).map (galoisCechSheet K L (fun i ↦ h * g i)).op _) =
    Additive.ofMul (h • u)
  rw [← deck_galoisCechSheet,op_comp,Functor.map_comp_apply]
  apply (unitsOnCover K L).symm.injective
  rw [AddEquiv.symm_apply_apply]
  exact (congrArg ((F).map (deck K L h).op) ((unitsOnCover K L).symm_apply_apply v).symm).trans
    (unitsOnCover_action K L h u)

def galoisToStandard (n : ℕ) (z : (C).X n) : (P).X n ⟶ A :=
  Rep.ofHom ⟨(Finsupp.linearCombination ℤ (fun g ↦ galoisCechValue K L n g z)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap, fun h ↦ by
    apply MonoidAlgebra.lhom_ext'
    intro (g : Fin (n+1) → G)
    apply LinearMap.ext_ring
    let v := fun g ↦ galoisCechValue K L n g z
    change Finsupp.linearCombination ℤ v ((Representation.ofMulAction ℤ (L ≃ₐ[K] L)
      (Fin (n+1) → G) h (.single g 1)).coeff) =
      (A).ρ h (Finsupp.linearCombination ℤ v (Finsupp.single g 1))
    rw [Representation.ofMulAction_single]
    change Finsupp.linearCombination ℤ v (Finsupp.single (h • g) 1) = _
    simpa only [Finsupp.linearCombination_single,one_smul] using galoisCechValue_translate K L n z g h⟩

theorem galoisToStandard_single (n : ℕ) (z : (C).X n) (g : Fin (n+1) → G) :
    (galoisToStandard K L n z).hom (.single g 1) = galoisCechValue K L n g z := by
  change Finsupp.linearCombination ℤ (fun g ↦ galoisCechValue K L n g z) (Finsupp.single g 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

omit [FiniteDimensional K L] [IsGalois K L] in
theorem galoisStandard_ext {n : ℕ} {f h : (P).X n ⟶ A}
    (eq : ∀ g : Fin (n+1) → G, f.hom (.single g 1) = h.hom (.single g 1)) : f = h := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply MonoidAlgebra.lhom_ext'
  intro g
  exact LinearMap.ext_ring (eq g)

omit [FiniteDimensional K L] [IsGalois K L] in
theorem galoisTuple_normalize {n : ℕ} (g : Fin (n+1) → G) :
    (g 0) • Fin.cons 1 (fun i ↦ (g 0)⁻¹ * g i.succ) = g := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change g 0 * 1 = _
    exact mul_one _
  · change g 0 * ((g 0)⁻¹ * g j.succ) = _
    exact mul_inv_cancel_left _ _

/-- Cochains of the one-chart étale cover in homogeneous group coordinates. -/
def galoisCechStandardEquiv (n : ℕ) : (C).X n ≃+ ((P).X n ⟶ A) := by
  let f : (C).X n →+ ((P).X n ⟶ A) := {
    toFun := galoisToStandard K L n
    map_zero' := galoisStandard_ext K L fun g ↦ by simp [galoisToStandard_single]
    map_add' := fun a b ↦ galoisStandard_ext K L fun g ↦ by
      change (galoisToStandard K L n (a+b)).hom _ =
        (galoisToStandard K L n a).hom _ + (galoisToStandard K L n b).hom _
      simp only [galoisToStandard_single,map_add] }
  apply AddEquiv.ofBijective f
  constructor
  · intro a b eq
    apply (galoisCechComponent K L n).addCommGroupIsoToAddEquiv.injective
    apply (galoisCechSheet_amalgamate K L (etaleUnits S) n
      (fun g ↦ (F).map (galoisCechSheet K L (Fin.cons 1 g)).op ((galoisCechComponent K L n).hom a))).unique
    · intro g
      rfl
    · intro g
      apply (unitsOnCover K L).injective
      exact (galoisToStandard_single K L n b _).symm.trans
        ((congrArg (fun m : (P).X n ⟶ A ↦ m.hom (.single (Fin.cons 1 g) 1)) eq.symm).trans
          (galoisToStandard_single K L n a _))
  · intro m
    obtain ⟨v,hv,_⟩ := galoisCechSheet_amalgamate K L (etaleUnits S) n
      (fun g ↦ (unitsOnCover K L).symm (m.hom (.single (Fin.cons 1 g) 1)))
    let z := (galoisCechComponent K L n).inv v
    have normalized (g : Fin n → G) : galoisCechValue K L n (Fin.cons 1 g) z =
        m.hom (.single (Fin.cons 1 g) 1) := by
      change unitsOnCover K L ((F).map _ ((galoisCechComponent K L n).hom ((galoisCechComponent K L n).inv v))) = _
      rw [Iso.inv_hom_id_apply,hv,AddEquiv.apply_symm_apply]
    refine ⟨z,galoisStandard_ext K L fun g ↦ ?_⟩
    change (galoisToStandard K L n z).hom _ = _
    rw [galoisToStandard_single,← galoisTuple_normalize K L g,galoisCechValue_translate,normalized]
    let t : Fin (n+1) → G := Fin.cons 1 (fun i ↦ (g 0)⁻¹ * g i.succ)
    have act : ((P).X n).ρ (g 0) (.single t 1) = MonoidAlgebra.single (g 0 • t) 1 :=
      Representation.ofMulAction_single (g 0) t (1 : ℤ)
    exact (Rep.hom_comm_apply m (g 0) (.single t 1)).symm.trans (congrArg m.hom act)

@[simp]
theorem galoisCechStandardEquiv_single (n : ℕ) (z : (C).X n) (g : Fin (n+1) → G) :
    (galoisCechStandardEquiv K L n z).hom (.single g 1) = galoisCechValue K L n g z :=
  galoisToStandard_single K L n z g

end DimensionGrowth.EtaleField
