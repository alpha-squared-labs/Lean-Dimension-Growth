/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.FiniteCoefficientExactSequence
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Functor.OfSequence

/-! Isomorphisms of finite levels descend along intrinsic scalar quotients. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EndpointOrthogonality
set_option quotPrecheck false

variable {C : Type*} [Category* C] [Abelian C]

/-- The map exhibits its target as the quotient by scalar multiples. -/
structure IsScalarQuotient {M N : C} (p : M ⟶ N) (a : ℕ) : Prop where
  epi : Epi p
  zero : (a • 𝟙 M) ≫ p = 0
  exact : (ShortComplex.mk (a • 𝟙 M) p zero).Exact

private theorem scalarQuotient_factor {A B U V : C} {p : A ⟶ B} {q : U ⟶ V} {a : ℕ}
    (P : IsScalarQuotient p a) (Q : IsScalarQuotient q a) (g : A ⟶ U) :
    ∃ l : B ⟶ V, p ≫ l = g ≫ q := by
  have : Epi p := P.epi
  have comm : (a • 𝟙 A) ≫ g = g ≫ (a • 𝟙 U) := by
    simp only [Preadditive.nsmul_comp,Preadditive.comp_nsmul,Category.id_comp,Category.comp_id]
  exact P.exact.desc' (g ≫ q) (by rw [← Category.assoc,comm,Category.assoc,Q.zero,comp_zero])

/-- Any upper-level isomorphism induces a lower-level isomorphism
commuting with the two specified quotient maps. -/
theorem scalarQuotient_descend {A B U V : C} {p : A ⟶ B} {q : U ⟶ V} {a : ℕ}
    (P : IsScalarQuotient p a) (Q : IsScalarQuotient q a) (e : A ≅ U) :
    ∃ v : B ≅ V, p ≫ v.hom = e.hom ≫ q := by
  have := P.epi
  have := Q.epi
  obtain ⟨v,hv⟩ := scalarQuotient_factor P Q e.hom
  obtain ⟨w,hw⟩ := scalarQuotient_factor Q P e.inv
  refine ⟨⟨v,w,?_,?_⟩,hv⟩
  · apply (cancel_epi p).mp
    rw [← Category.assoc,hv,Category.assoc,hw,Iso.hom_inv_id_assoc,Category.comp_id]
  · apply (cancel_epi q).mp
    rw [← Category.assoc,hw,Category.assoc,hv,Iso.inv_hom_id_assoc,Category.comp_id]

variable (F G : ℕᵒᵖ ⥤ C) (a : ℕ → ℕ)
local notation "p" n:arg => F.map (homOfLE (Nat.le_succ n)).op
local notation "q" n:arg => G.map (homOfLE (Nat.le_succ n)).op
local notation "I" n:arg => (F.obj (op n) ≅ G.obj (op n))

/-- Finite nonempty level isomorphism sets and the intrinsic quotient
property give a single isomorphism of the entire sheaf diagrams. -/
@[no_expose] def scalarQuotientTowerIso (hF : ∀ n, IsScalarQuotient (p n) (a n))
    (hG : ∀ n, IsScalarQuotient (q n) (a n)) (fin : ∀ n, Finite (I n))
    (has : ∀ n, Nonempty (I n)) : F ≅ G := by
  apply Nonempty.some
  let lower (n : ℕ) (e : I (n+1)) := (scalarQuotient_descend (hF n) (hG n) e).choose
  let D := Functor.ofOpSequence (C := Type _) (X := fun n ↦ I n) (fun n ↦ ↾(lower n))
  have (j : ℕᵒᵖ) : Finite (D.obj j) := fin j.unop
  have (j : ℕᵒᵖ) : Nonempty (D.obj j) := has j.unop
  obtain ⟨x,hx⟩ := nonempty_sections_of_finite_inverse_system D
  let e (n : ℕ) : I n := x (op n)
  let u : F ⟶ G := NatTrans.ofOpSequence (fun n ↦ (e n).hom) (by
    intro n
    have h := @hx (op (n+1)) (op n) (homOfLE n.le_succ).op
    dsimp only [D] at h
    rw [Functor.ofOpSequence_map_homOfLE_succ] at h
    have eq : lower n (e (n+1)) = e n := h
    rw [← eq]
    exact (scalarQuotient_descend (hF n) (hG n) (e (n+1))).choose_spec)
  have (j : ℕᵒᵖ) : IsIso (u.app j) := inferInstanceAs (IsIso (e j.unop).hom)
  have := NatIso.isIso_of_isIso_app u
  exact ⟨asIso u⟩

end DimensionGrowth.EndpointOrthogonality
