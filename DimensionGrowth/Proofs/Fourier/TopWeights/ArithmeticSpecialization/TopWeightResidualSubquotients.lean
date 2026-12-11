/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksCore.CategoryTheory.Abelian.SerreClass.Weak
public import StacksCore.CategoryTheory.Abelian.ShortExact
public import Mathlib.Basic.Finite.Sigma

/-! Subquotients of residual monodromy objects and extensions at all
precisions. This argument takes place in the abelian category of lisse
sheaves when applied to compact cohomology on a common open. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C]

/-- Every quotient of every subobject of the indicated object satisfies `P`. -/
def allSubquotients (P : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∀ {A Q : C} (i : A ⟶ X) [Mono i] (q : A ⟶ Q) [Epi q], P Q

omit [Abelian C] in
theorem allSubquotients_self {P : ObjectProperty C} {X : C} (h : allSubquotients P X) : P X :=
  h (𝟙 X) (𝟙 X)

/-- The subquotient condition is Serre as soon as the property tested on
the pieces contains zero and is closed under isomorphisms and extensions. -/
theorem allSubquotients_isSerreClass (P : ObjectProperty C) [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderExtensions] : (allSubquotients P).IsSerreClass where
  exists_zero := by
    refine ⟨0, isZero_zero C, ?_⟩
    intro A Q i _ q _
    let Z : ObjectProperty C := IsZero
    exact P.prop_of_isZero (Z.prop_of_epi q (Z.prop_of_mono i (isZero_zero C)))
  prop_of_mono f _ good := by
    intro A Q i _ q _
    exact good (i ≫ f) q
  prop_of_epi f _ good := by
    intro A Q i _ q _
    exact good (pullback.fst f i) (pullback.snd f i ≫ q)
  prop_X₂_of_shortExact {S} ex a c := by
    intro U Q i _ q _
    have := ex.mono_f
    let g := i ≫ S.g
    let k := kernel.ι g
    let v := k ≫ q
    let w := Limits.image.ι v
    let p := cokernel.π w
    have h : (k ≫ i) ≫ S.g = 0 := by simp [k,g]
    let α := ex.exact.lift (k ≫ i) h
    have : Mono α := mono_of_mono_fac (ex.exact.lift_f (k ≫ i) h)
    have left := a α (factorThruImage v)
    have fac : k ≫ q ≫ p = 0 := by
      change k ≫ q ≫ cokernel.π (Limits.image.ι v) = 0
      rw [←Category.assoc, show k ≫ q = factorThruImage v ≫ Limits.image.ι v from (Limits.image.fac v).symm]
      rw [Category.assoc, cokernel.condition, comp_zero]
    let d := cokernel.desc k (q ≫ p) fac
    have : Epi d := epi_of_epi_fac (cokernel.π_desc k (q ≫ p) fac)
    have right := c (Abelian.factorThruCoimage g) d
    exact P.prop_X₂_of_shortExact (S := ShortComplex.mk w p (cokernel.condition w))
      (ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel w) inferInstance inferInstance) left right

/-- The functor on subobjects induced by a faithful zero-preserving functor
which preserves monomorphisms reflects the inclusion order. -/
theorem subobject_le_of_functor_mk_le {D : Type*} [Category* D] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.Faithful] [F.PreservesMonomorphisms] [F.PreservesZeroMorphisms]
    {X : C} (A B : Subobject X) (h : Subobject.mk (F.map A.arrow) ≤ Subobject.mk (F.map B.arrow)) :
    A ≤ B := by
  let d := Subobject.ofMkLEMk (F.map A.arrow) (F.map B.arrow) h
  have fac : d ≫ F.map B.arrow = F.map A.arrow := Subobject.ofMkLEMk_comp h
  have zero : A.arrow ≫ cokernel.π B.arrow = 0 := by
    apply F.map_injective
    rw [F.map_comp, ←fac, Category.assoc, ←F.map_comp, cokernel.condition, F.map_zero, comp_zero, F.map_zero]
  exact Subobject.le_of_comm (Abelian.monoLift B.arrow A.arrow zero) (Abelian.monoLift_comp _ _ _)

/-- Finiteness of the subobject lattice can be tested by a faithful stalk. -/
theorem finite_subobjects_of_functor {D : Type*} [Category* D] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.Faithful] [F.PreservesMonomorphisms] [F.PreservesZeroMorphisms]
    (X : C) [Finite (Subobject (F.obj X))] : Finite (Subobject X) :=
  Finite.of_injective (fun A : Subobject X ↦ Subobject.mk (F.map A.arrow))
    (fun A B e ↦ le_antisymm (subobject_le_of_functor_mk_le F A B e.le)
      (subobject_le_of_functor_mk_le F B A e.ge))

/-- A single finite family of objects enumerates, up to isomorphism,
every quotient of every subobject of `X`. -/
theorem finite_subquotient_family (X : C) [Finite (Subobject X)] :
    ∃ (n : ℕ) (T : Fin n → C),
      (∀ i, ∃ (A : C) (f : A ⟶ X) (q : A ⟶ T i), Mono f ∧ Epi q) ∧
      ∀ {A Q : C} (f : A ⟶ X) [Mono f] (q : A ⟶ Q) [Epi q], ∃ i, Nonempty (T i ≅ Q) := by
  classical
  have (A : Subobject X) : Finite (Subobject (A : C)) := Finite.of_injective _ (Subobject.map_obj_injective A.arrow)
  let I := Σ A : Subobject X, Subobject (A : C)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let T (i : I) := cokernel i.2.arrow
  refine ⟨_,fun i ↦ T (e.symm i), ?_, ?_⟩
  · intro i
    let b := e.symm i
    exact ⟨b.1,b.1.arrow,cokernel.π b.2.arrow,inferInstance,inferInstance⟩
  · intro A Q f _ q _
    let U := Subobject.mk f
    let p := (Subobject.underlyingIso f).hom ≫ q
    let g := (kernelSubobject p).arrow
    let j : I := ⟨U,kernelSubobject p⟩
    refine ⟨e j, ?_⟩
    change Nonempty (T (e.symm (e j)) ≅ Q)
    rw [e.symm_apply_apply]
    change Nonempty (cokernel g ≅ Q)
    have z : kernel.ι p ≫ cokernel.π g = 0 := by
      rw [←kernelSubobject_arrow' p,Category.assoc,cokernel.condition,comp_zero]
    let a := cokernel.desc g p (kernelSubobject_arrow_comp p)
    let b := Abelian.epiDesc p (cokernel.π g) z
    exact ⟨⟨a,b,by rw [←cancel_epi (cokernel.π g)]; simp [a,b],by rw [←cancel_epi p]; simp [a,b]⟩⟩

/-- One finite enumeration of the subquotients of a finite family
tests all its members against every isomorphism-invariant property. -/
theorem finite_family_subquotient_generators {I : Type*} [Finite I] (V : I → C)
    [∀ i, Finite (Subobject (V i))] :
    ∃ (n : ℕ) (T : Fin n → C),
      (∀ j, ∃ (i : I) (A : C) (f : A ⟶ V i) (q : A ⟶ T j), Mono f ∧ Epi q) ∧
      ∀ (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms], (∀ j, P (T j)) → ∀ i, allSubquotients P (V i) := by
  classical
  choose count family piece covers using fun i ↦ finite_subquotient_family (V i)
  let J := Σ i : I, Fin (count i)
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin J
  refine ⟨n,fun j ↦ family (e.symm j).1 (e.symm j).2, ?_, ?_⟩
  · intro j
    exact ⟨_,piece (e.symm j).1 (e.symm j).2⟩
  · intro P _ test i A Y f _ q _
    obtain ⟨j,⟨v⟩⟩ := covers i f q
    let Q₀ (t : J) := P (family t.1 t.2)
    exact P.prop_of_iso v ((congrArg Q₀ (e.symm_apply_apply (⟨i,j⟩ : J))).mp (test _))

/-- All precisions and degrees of a row with exact residual sequences
are governed by one finite family of subquotients of the residual rows.
The test on the family may be any extension-closed property containing
zero and invariant under isomorphism. -/
theorem finite_residual_generators {I : Type*} [Finite I] (V : I → C)
    [∀ i, Finite (Subobject (V i))] (H : ℕ → ℤ → C)
    (base : ∀ q, IsZero (H 0 q) ∨ ∃ i, Nonempty (V i ≅ H 0 q))
    (step : ∀ d q, ∃ (a : H 0 q ⟶ H (d+1) q) (b : H (d+1) q ⟶ H d q)
      (z : a ≫ b = 0), (ShortComplex.mk a b z).Exact) :
    ∃ (n : ℕ) (T : Fin n → C),
      (∀ j, ∃ (i : I) (A : C) (f : A ⟶ V i) (q : A ⟶ T j), Mono f ∧ Epi q) ∧
      ∀ (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
        [P.IsClosedUnderExtensions], (∀ j, P (T j)) → ∀ d q, P (H d q) := by
  obtain ⟨n,T,pieces,tests⟩ := finite_family_subquotient_generators V
  refine ⟨n,T,pieces,?_⟩
  intro P _ _ _ test
  let Q := allSubquotients P
  have : Q.IsSerreClass := allSubquotients_isSerreClass P
  have res (i : I) : Q (V i) := tests P test i
  have zero (q : ℤ) : Q (H 0 q) := by
    rcases base q with h | ⟨i,⟨v⟩⟩
    · exact Q.prop_of_isZero h
    · exact Q.prop_of_iso v (res i)
  have all (d : ℕ) (q : ℤ) : Q (H d q) := by
    induction d with
    | zero => exact zero q
    | succ d ih =>
      obtain ⟨a,b,z,h⟩ := step d q
      exact Q.prop_X₂_of_exact h (zero q) ih
  exact fun d q ↦ allSubquotients_self (all d q)

end DimensionGrowth.Deligne
