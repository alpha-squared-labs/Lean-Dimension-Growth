/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDegree
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Hilbert-function filtration by degree in the distinguished
coordinate. The partial elimination ideals use the original ideal
over the same field in every degree. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- The i-th coefficient when the first coordinate is the polynomial variable. -/
def projectionHeadCoeff (i : ℕ) : Poly k (n+1) →ₗ[k] Poly k n :=
  ((Polynomial.lcoeff (Poly k n) i).restrictScalars k).comp (finSuccEquiv k n).toLinearMap

/-- The i-th partial elimination ideal in the remaining coordinates. -/
def partialEliminationIdeal (I : Ideal (Poly k (n+1))) (i : ℕ) : Ideal (Poly k n) :=
  (I.comap (finSuccEquiv k n).symm.toRingHom).leadingCoeffNth i

theorem partialEliminationIdeal_mono (I : Ideal (Poly k (n+1))) {i j : ℕ} (le : i ≤ j) :
    partialEliminationIdeal I i ≤ partialEliminationIdeal I j := Ideal.leadingCoeffNth_mono _ le

theorem mem_partialEliminationIdeal (I : Ideal (Poly k (n+1))) (i : ℕ) (g : Poly k n) :
    g ∈ partialEliminationIdeal I i ↔ ∃ F ∈ I, (∀ j, i < j → projectionHeadCoeff j F = 0) ∧
      projectionHeadCoeff i F = g := by
  let e := finSuccEquiv k n
  constructor
  · rintro ⟨p,⟨deg,mem⟩,eq⟩
    refine ⟨e.symm p,mem,fun j hj ↦ ?_,?_⟩
    · change (e (e.symm p)).coeff j = 0
      rw [e.apply_symm_apply]
      exact Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.mem_degreeLE.mp deg).trans_lt (by exact_mod_cast hj))
    · change (e (e.symm p)).coeff i = g
      rw [e.apply_symm_apply]
      exact eq
  · rintro ⟨F,mem,small,eq⟩
    refine ⟨e F,⟨Polynomial.mem_degreeLE.mpr (Polynomial.natDegree_le_iff_degree_le.mp
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr small)),?_⟩,eq⟩
    change e.symm (e F) ∈ I
    rwa [e.symm_apply_apply]

private theorem degree_cons (a : ℕ) (m : Fin n →₀ ℕ) : (m.cons a).degree = a+m.degree := by
  simpa only [Finsupp.cons_zero,Finsupp.tail_cons] using Finsupp.degree_eq_zero_add_tail (m.cons a)

/-- Taking the component of total degree i+s takes the component of
degree s in the coefficient of the i-th power of the head variable. -/
theorem projectionHeadCoeff_homogeneousComponent (F : Poly k (n+1)) (i s : ℕ) :
    projectionHeadCoeff i (homogeneousComponent (i+s) F) = homogeneousComponent s (projectionHeadCoeff i F) := by
  ext m
  change ((finSuccEquiv k n (homogeneousComponent (i+s) F)).coeff i).coeff m = _
  rw [finSuccEquiv_coeff_coeff,coeff_homogeneousComponent,coeff_homogeneousComponent,degree_cons]
  simp only [Nat.add_left_cancel_iff]
  split_ifs
  · exact (finSuccEquiv_coeff_coeff m F i).symm
  · rfl

private theorem headCoeff_component_zero (F : Poly k (n+1)) (j t : ℕ) (van : projectionHeadCoeff j F = 0) :
    projectionHeadCoeff j (homogeneousComponent t F) = 0 := by
  ext m
  have h := congrArg (fun g : Poly k n ↦ g.coeff m) van
  change ((finSuccEquiv k n F).coeff j).coeff m = _ at h
  change ((finSuccEquiv k n (homogeneousComponent t F)).coeff j).coeff m = _
  rw [finSuccEquiv_coeff_coeff] at h ⊢
  simp [coeff_homogeneousComponent,h]

/-- A homogeneous coefficient in a partial elimination ideal has a
relation of the correct total degree, with all higher head coefficients zero. -/
theorem partialEliminationIdeal_homogeneousWitness (I : Ideal (Poly k (n+1)))
    (graded : ∀ F ∈ I, ∀ t, homogeneousComponent t F ∈ I) {i s : ℕ} {g : Poly k n}
    (mem : g ∈ partialEliminationIdeal I i) (hom : g.IsHomogeneous s) :
    ∃ F ∈ I, F.IsHomogeneous (i+s) ∧ (∀ j, i<j → projectionHeadCoeff j F=0) ∧ projectionHeadCoeff i F=g := by
  obtain ⟨F,hF,small,top⟩ := (mem_partialEliminationIdeal I i g).mp mem
  refine ⟨_,graded F hF (i+s),homogeneousComponent_isHomogeneous _ _,
    fun j hj ↦ headCoeff_component_zero F j _ (small j hj),?_⟩
  rw [projectionHeadCoeff_homogeneousComponent,top,homogeneousComponent_of_mem hom]
  simp

/-- Forms of total degree t and head degree strictly below h. -/
def projectionHeadSlice (k : Type) [Field k] (n t h : ℕ) : Submodule k (Poly k (n+1)) :=
  homogeneousSubmodule (Fin (n+1)) k t ⊓ ⨅ j : {j : ℕ // h ≤ j}, (projectionHeadCoeff (k:=k) j.val).ker

theorem mem_projectionHeadSlice (F : Poly k (n+1)) (t h : ℕ) :
    F ∈ projectionHeadSlice k n t h ↔ F.IsHomogeneous t ∧ ∀ j, h ≤ j → projectionHeadCoeff j F=0 := by
  simp only [projectionHeadSlice,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]
  rfl

instance (t h : ℕ) : Module.Finite k (projectionHeadSlice k n t h) :=
  Module.Finite.of_injective (Submodule.inclusion (show projectionHeadSlice k n t h ≤
    homogeneousSubmodule (Fin (n+1)) k t from inf_le_left)) (Submodule.inclusion_injective _)

/-- The rank of the image of a filtered piece modulo the original ideal. -/
def projectionFilteredRank (I : Ideal (Poly k (n+1))) (t h : ℕ) : ℕ :=
  finrank k ((projectionHeadSlice k n t h).map (Ideal.Quotient.mkₐ k I).toLinearMap)

private theorem rank_filteredMap_le {U V Z : Type} [AddCommGroup U] [Module k U] [Module.Finite k U]
    [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]
    (f : U →ₗ[k] V) (g : U →ₗ[k] Z) (old : Submodule k V) [Module.Finite k old]
    (rel : ∀ x, g x = 0 → f x ∈ old) : finrank k f.range ≤ finrank k old + finrank k g.range := by
  let h := old.mkQ.comp f
  let p := old.mkQ.domRestrict f.range
  have smaller : g.ker ≤ h.ker := fun x hx ↦ (Submodule.Quotient.mk_eq_zero old).mpr (rel x hx)
  have cap := Submodule.finrank_mono smaller
  have rh := h.finrank_range_add_finrank_ker
  have rg := g.finrank_range_add_finrank_ker
  have rp := p.finrank_range_add_finrank_ker
  have same : p.range=h.range := by
    rw [show p.range=f.range.map old.mkQ from LinearMap.range_domRestrict ..,LinearMap.range_comp]
  let inc := (f.range.subtype.comp p.ker.subtype).codRestrict old (fun x ↦
    (Submodule.Quotient.mk_eq_zero old).mp x.property)
  have inject : Function.Injective inc := by
    intro x y eq
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : old ↦ (z : V)) eq
  have kr := LinearMap.finrank_le_finrank_of_injective inject
  rw [same] at rp
  omega

/-- One step of the partial elimination filtration, in the original
total grading. The previous filtered rank may contain arbitrary components. -/
theorem projectionFilteredRank_succ_le (I : Ideal (Poly k (n+1)))
    (graded : ∀ F ∈ I, ∀ t, homogeneousComponent t F ∈ I) (i s : ℕ) :
    projectionFilteredRank I (i+s) (i+1) ≤ projectionFilteredRank I (i+s) i +
      hilbertFunction (partialEliminationIdeal I i) s := by
  let t := i+s
  let V := projectionHeadSlice k n t (i+1)
  let q := (Ideal.Quotient.mkₐ k I).toLinearMap
  let old := (projectionHeadSlice k n t i).map q
  let f := q.comp V.subtype
  let K := partialEliminationIdeal I i
  let g := (Ideal.Quotient.mkₐ k K).toLinearMap.comp ((projectionHeadCoeff i).comp V.subtype)
  have rel (x : V) (van : g x=0) : f x ∈ old := by
    obtain ⟨hom,small⟩ := (mem_projectionHeadSlice x.val t _).mp x.property
    have mem : projectionHeadCoeff i x.val ∈ K := Ideal.Quotient.eq_zero_iff_mem.mp van
    obtain ⟨F,hF,homF,smallF,coeff⟩ := partialEliminationIdeal_homogeneousWitness I graded mem
      (hom.finSuccEquiv_coeff_isHomogeneous i s rfl)
    refine ⟨x.val-F,(mem_projectionHeadSlice _ _ _).mpr ⟨hom.sub homF,fun j hj ↦ ?_⟩,?_⟩
    · rw [map_sub]
      rcases eq_or_lt_of_le hj with rfl|lt
      · rw [coeff,sub_self]
      · rw [small j (by omega),smallF j lt,sub_zero]
    · change q (x.val-F)=q x.val
      rw [map_sub,show q F=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hF,sub_zero]
  have upper : g.range ≤ (homogeneousSubmodule (Fin n) k s).map (Ideal.Quotient.mkₐ k K).toLinearMap := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,((mem_projectionHeadSlice _ _ _).mp x.property).1.finSuccEquiv_coeff_isHomogeneous i s rfl,rfl⟩
  have bound := rank_filteredMap_le f g old rel
  change finrank k (V.map q) ≤ finrank k old + _
  rw [show f.range = V.map q from LinearMap.range_domRestrict ..] at bound
  exact bound.trans (Nat.add_le_add_left (Submodule.finrank_mono upper) _)

/-- A degree-t form has no head coefficient above t. -/
theorem projectionFilteredRank_full (I : Ideal (Poly k (n+1))) (t : ℕ) :
    projectionFilteredRank I t (t+1) = hilbertFunction I t := by
  have eq : projectionHeadSlice k n t (t+1) = homogeneousSubmodule (Fin (n+1)) k t := by
    apply le_antisymm inf_le_left
    intro F hF
    exact (mem_projectionHeadSlice _ _ _).mpr ⟨hF,fun j hj ↦ Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt ((natDegree_finSuccEquiv F).le.trans ((degreeOf_le_totalDegree F 0).trans hF.totalDegree_le)) hj)⟩
  exact congrArg (fun U : Submodule k (Poly k (n+1)) ↦ finrank k (U.map (Ideal.Quotient.mkₐ k I).toLinearMap)) eq

/-- If the M-th partial elimination ideal has at most the Hilbert
function of d affine variables, its total contribution is at most the
Hilbert function of projective d-space. -/
theorem partialElimination_hilbertBound (I : Ideal (Poly k (n+1)))
    (graded : ∀ F ∈ I, ∀ t, homogeneousComponent t F ∈ I) (M d t : ℕ) (large : M ≤ t)
    (tail : ∀ s, hilbertFunction (partialEliminationIdeal I M) s ≤ d.multichoose s) :
    hilbertFunction I t ≤ projectionFilteredRank I t M + (t+d).choose d := by
  have step (i) (lo : M ≤ i) (hi : i ≤ t) :
      projectionFilteredRank I t (i+1) ≤ projectionFilteredRank I t i + d.multichoose (t-i) := by
    have bound := projectionFilteredRank_succ_le I graded i (t-i)
    rw [Nat.add_sub_of_le hi] at bound
    exact bound.trans (Nat.add_le_add_left ((hilbertFunction_antitone (partialEliminationIdeal_mono I lo) _).trans (tail _)) _)
  have sum (s : ℕ) (hs : M+s ≤ t+1) :
      projectionFilteredRank I t (M+s) ≤ projectionFilteredRank I t M +
        ∑ j ∈ Finset.range s,d.multichoose (t-(M+j)) := by
    induction s with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ,←Nat.add_assoc]
      exact (step (M+j) (by omega) (by omega)).trans (by
        simpa only [Nat.add_assoc] using Nat.add_le_add_right (ih (by omega)) (d.multichoose (t-(M+j))))
  have sumAll := sum (t-M+1) (by omega)
  rw [show M+(t-M+1)=t+1 by omega,projectionFilteredRank_full] at sumAll
  have reflected : (∑ j ∈ Finset.range (t-M+1),d.multichoose (t-(M+j))) =
      ∑ j ∈ Finset.range (t-M+1),d.multichoose j := by
    convert Finset.sum_range_reflect (fun j ↦ d.multichoose j) (t-M+1) using 1
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (Nat.multichoose d) (by omega)
  rw [reflected,Nat.sum_range_multichoose] at sumAll
  exact sumAll.trans (Nat.add_le_add_left (Nat.choose_le_choose d (by omega)) _)

end DimensionGrowth
