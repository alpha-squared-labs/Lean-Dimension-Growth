/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierComponentCoordinate
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
public import DimensionGrowth.Statements.Local
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Artin–Schreier nontriviality for nonconstant polynomial phases on
top-dimensional geometric components in bounded-complexity families. -/

@[expose] public noncomputable section
open scoped Classical IntermediateField
open Module MvPolynomial
namespace DimensionGrowth

/-- A marked transcendental function can be retained when extracting a
transcendence basis from generators of an affine coordinate domain. -/
theorem fourierPhase_markedBasis {k A : Type} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] {n r : ℕ} (x : Fin n → A)
    (gen : Algebra.adjoin k (Set.range x) = ⊤) (dim : ringKrullDim A = r)
    (j : Fin n) (tr : Transcendental k (x j)) :
    ∃ (a : Fin r → Fin n) (t : Fin r), x (a t) = x j ∧ AlgebraicIndependent k (x ∘ a) := by
  let : Algebra.IsIntegral (Algebra.adjoin k (Set.range x)) A :=
    Algebra.isIntegral_of_surjective fun u ↦ ⟨⟨u,gen ▸ Algebra.mem_top⟩,rfl⟩
  let : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) A := Algebra.IsIntegral.isAlgebraic
  have one : AlgebraicIndepOn k id ({x j} : Set A) :=
    (algebraicIndependent_singleton_iff (⟨x j,rfl⟩ : ({x j} : Set A))).mpr tr
  obtain ⟨S,marked,contained,basis⟩ := exists_isTranscendenceBasis_between
    ({x j} : Set A) (Set.range x) (Set.singleton_subset_iff.mpr (Set.mem_range_self j)) one
  let : Finite S := ((Set.finite_range x).subset contained).to_subtype
  let := Fintype.ofFinite S
  have card : Fintype.card S = r := by
    rw [finiteType_dimension_eq_trdeg (k:=k),← basis.cardinalMk_eq_trdeg] at dim
    simpa using dim
  let e := (Fintype.equivFinOfCardEq card).symm
  choose a ha using fun i ↦ contained (e i).property
  let f : S := ⟨x j,marked rfl⟩
  refine ⟨a,e.symm f,?_,?_⟩
  · exact (ha _).trans (congrArg Subtype.val (e.apply_symm_apply f))
  · have eq : x ∘ a = Subtype.val ∘ e := funext ha
    rw [eq]
    exact basis.1.comp e e.injective

/-- If coordinates generate the domain as an algebra, their images
generate its function field as an intermediate field. -/
theorem fourierPhase_generatesFractionField {k A F : Type} [Field k] [CommRing A] [IsDomain A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsScalarTower k A F]
    [IsFractionRing A F] {n : ℕ} (x : Fin n → A) (gen : Algebra.adjoin k (Set.range x) = ⊤) :
    IntermediateField.adjoin k (Set.range (algebraMap A F ∘ x)) = ⊤ := by
  let L := IntermediateField.adjoin k (Set.range (algebraMap A F ∘ x))
  let ι := IsScalarTower.toAlgHom k A F
  have sub : Algebra.adjoin k (Set.range x) ≤ L.toSubalgebra.comap ι := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin k _ (Set.mem_range_self i)
  have mem (v : A) : algebraMap A F v ∈ L := sub (gen ▸ Algebra.mem_top)
  apply top_unique
  intro y _
  obtain ⟨u,v,_,rfl⟩ := IsFractionRing.div_surjective A y
  exact L.div_mem (mem _) (mem _)

/-- Algebraic closedness converts nonconstancy on the given geometric
component to transcendence of the phase in its coordinate ring. -/
theorem fourierPhase_component_transcendental {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
    (C : Set (Vec k n)) [(vanishingIdeal k C).IsPrime] (P : Poly k n)
    (nonconstant : ∃ x ∈ C, ∃ y ∈ C, eval x P ≠ eval y P) :
    Transcendental k (Ideal.Quotient.mkₐ k (vanishingIdeal k C) P) := by
  let I := vanishingIdeal k C
  let A := Poly k n ⧸ I
  let q := Ideal.Quotient.mkₐ k I
  intro alg
  let : Module.Finite k (Algebra.adjoin k {q P}) :=
    Algebra.finite_adjoin_simple_of_isIntegral alg.isIntegral
  let t : Algebra.adjoin k {q P} := ⟨q P,Algebra.self_mem_adjoin_singleton _ _⟩
  obtain ⟨v,hv⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=k)).2 t
  have eq : q (MvPolynomial.C v) = q P := congrArg Subtype.val hv
  have mem : P - MvPolynomial.C v ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((map_sub q _ _).trans (sub_eq_zero.mpr eq.symm))
  obtain ⟨x,hx,y,hy,ne⟩ := nonconstant
  have zero (z) (hz : z ∈ C) : eval z P = v := by
    simpa [sub_eq_zero] using mem_vanishingIdeal_iff.mp mem z hz
  exact ne ((zero x hx).trans (zero y hy).symm)

/-- The phase and original affine coordinates give a projection of uniformly
bounded generic degree in every dimension. One target coordinate is the phase
itself. The degree bound precedes the choice of field and component. -/
theorem fourierPhase_uniformMarkedProjection (n e b d : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (S C : Set (Vec k n)) (P : Poly k n),
      complexity S b → affineDim S = e → topComponent S C e → P.totalDegree ≤ d →
      (∃ x ∈ C, ∃ y ∈ C, eval x P ≠ eval y P) →
      let A := Poly k n ⧸ vanishingIdeal k C
      ∀ (F : Type) [Field F] [Algebra k F] [Algebra A F] [IsScalarTower k A F]
        [IsFractionRing A F], ∃ (y : Fin e → Poly k n) (t : Fin e), y t = P ∧
          (∀ i, y i = P ∨ ∃ j, y i = X j) ∧
          let v := fun i ↦ algebraMap A F (Ideal.Quotient.mk (vanishingIdeal k C) (y i))
          AlgebraicIndependent k v ∧ FiniteDimensional (IntermediateField.adjoin k (Set.range v)) F ∧
            finrank (IntermediateField.adjoin k (Set.range v)) F ≤ N := by
  obtain ⟨b',images⟩ := parametrizedImage_complexity n 0 (n+1) b (max d 1)
  obtain ⟨N,uniform⟩ := fourierCoordinate_uniformProjection (n+1) e b'
  refine ⟨N,?_⟩
  intro k _ _ S C P size dim top deg nonconstant A F _ _ _ _ _
  let I := vanishingIdeal k C
  let : I.IsPrime := top.2.1
  let : IsDomain A := inferInstanceAs (IsDomain (Poly k n ⧸ I))
  let q := Ideal.Quotient.mkₐ k I
  let coords : Fin (n+1) → Poly k n := Fin.cons P X
  let out (i : Fin (n+1)) := rename (Fin.castAdd 0) (coords i)
  let G := parametrizedImage S out
  have sizeG : complexity G b' := images k S out size (by
    intro i
    apply (totalDegree_rename_le ..).trans
    cases i using Fin.cases with
    | zero => exact deg.trans (le_max_left ..)
    | succ j => exact (totalDegree_X _).le.trans (le_max_right ..))
  have dimG : dimAtMost G e := dimAtMost_of_affineDim_le _ (by
    simpa only [dim,Nat.cast_zero,add_zero] using parametrizedImage_dimension (a:=0) S out)
  let y (i : Fin (n+1)) : A := q (coords i)
  have gen : Algebra.adjoin k (Set.range y) = ⊤ := by
    have usual : Algebra.adjoin k (Set.range (fun i : Fin n ↦ q (X i))) = ⊤ := by
      rw [Algebra.adjoin_range_eq_range_aeval,AlgHom.range_eq_top]
      have eq : aeval (R:=k) (fun i : Fin n ↦ q (X i)) = q := by ext i; simp
      rw [eq]
      exact Ideal.Quotient.mk_surjective
    apply top_unique
    rw [← usual]
    apply Algebra.adjoin_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.succ,by simp [y,coords]⟩
  let ι := IsScalarTower.toAlgHom k A F
  have vanish (h : Poly k (n+1)) (hG : h ∈ vanishingIdeal k G) :
      aeval (ι ∘ y) h = 0 := by
    have rel : aeval coords h ∈ vanishingIdeal k S := by
      intro x hx
      have point : (fun i ↦ eval x (coords i)) ∈ G := by
        refine ⟨x,hx,0,funext fun i ↦ ?_⟩
        rw [show out i = _ from rfl,eval_rename]
        exact congrArg (fun v ↦ eval v (coords i)) (funext fun j ↦ Fin.append_left x 0 j)
      have sub : (aeval (R:=k) x).comp (aeval coords) =
          aeval (R:=k) (fun i ↦ eval x (coords i)) := by ext i; simp
      exact (DFunLike.congr_fun sub h).trans (hG _ point)
    have inI : aeval coords h ∈ I := fun z hz ↦ top.2.2.2 hz _ rel
    have sub : (ι.comp q).comp (aeval coords) = aeval (ι ∘ y) := by ext i; simp [y]
    rw [← sub]
    change ι (q (aeval coords h))=0
    rw [show q (aeval coords h) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr inI,map_zero]
  have tr : Transcendental k (y 0) := by
    simpa [y,coords,q,I] using fourierPhase_component_transcendental C P nonconstant
  obtain ⟨a,t,hit,ind⟩ := fourierPhase_markedBasis y gen top.2.2.1 0 tr
  have indep : AlgebraicIndependent k ((ι ∘ y) ∘ a) :=
    ind.map' (f:=ι) (IsFractionRing.injective A F)
  let v := (ι ∘ y) ∘ a
  let B := IntermediateField.adjoin k (Set.range v)
  have genF : IntermediateField.adjoin k (Set.range (ι ∘ y)) = ⊤ :=
    fourierPhase_generatesFractionField y gen
  have absolute : IntermediateField.adjoin B (Set.range (ι ∘ y)) = ⊤ := by
    apply top_unique
    intro f _
    have le : IntermediateField.adjoin k (Set.range (ι ∘ y)) ≤
        (IntermediateField.adjoin B (Set.range (ι ∘ y))).restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin _ _)
    exact le (genF ▸ Set.mem_univ f)
  obtain ⟨fd,bound⟩ := uniform k F G sizeG dimG (ι ∘ y) vanish a indep
  change FiniteDimensional B (IntermediateField.adjoin B (Set.range (ι ∘ y))) at fd
  change finrank B (IntermediateField.adjoin B (Set.range (ι ∘ y))) ≤ N at bound
  rw [absolute] at fd bound
  let equiv := (IntermediateField.topEquiv (F := B) (E := F)).toLinearEquiv
  let f (i : Fin e) := if i = t then P else coords (a i)
  refine ⟨f,t,ite_eq_left rfl,?_,?_⟩
  · intro i
    by_cases eq : i = t
    · exact Or.inl (ite_eq_left eq)
    · rw [show f i = coords (a i) from ite_eq_right eq]
      cases a i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j,rfl⟩
  · have values : (fun i ↦ algebraMap A F (Ideal.Quotient.mk (vanishingIdeal k C) (f i))) = v := by
      funext i
      by_cases eq : i = t
      · subst i
        simp only [f,ite_eq_left rfl,Function.comp_apply,v,hit]
        rfl
      · simp only [f,ite_eq_right eq]; rfl
    rw [values]
    exact ⟨indep,equiv.finiteDimensional,equiv.finrank_eq.ge.trans bound⟩

/-- Adjoining the phase as a graph coordinate retains all the original
generators. For every top component on which the polynomial is nonconstant,
the Artin–Schreier polynomial is irreducible in its actual function field.
The cutoff precedes the base field, component, coefficients and affine twist. -/
theorem fourierPhase_uniformGeometricComponent (n e b d : ℕ) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p],
      p₀ < p → ∀ (S C : Set (Vec k n)) (P : Poly k n),
      complexity S b → affineDim S = e → topComponent S C e → P.totalDegree ≤ d →
      (∃ x ∈ C, ∃ y ∈ C, eval x P ≠ eval y P) →
      let A : Type := Poly k n ⧸ vanishingIdeal k C
      ∀ (F : Type) [Field F] [Algebra k F] [Algebra A F] [IsScalarTower k A F]
        [IsFractionRing A F], ∀ (u c : k), u ≠ 0 → Irreducible
          ((Polynomial.X : Polynomial F) ^ p - Polynomial.X - Polynomial.C (algebraMap k F u *
            algebraMap A F (Ideal.Quotient.mk (vanishingIdeal k C) P) + algebraMap k F c) : Polynomial F) := by
  obtain ⟨N,all⟩ := fourierPhase_uniformMarkedProjection n e b d
  refine ⟨N,?_⟩
  intro k _ _ p _ _ hp S C P size dim top deg nc A F _ _ _ _ _ u c nz
  obtain ⟨y,t,mark,_,ind,fd,bound⟩ := all k S C P size dim top deg nc F
  let v := fun i ↦ algebraMap A F (Ideal.Quotient.mk (vanishingIdeal k C) (y i))
  have : FiniteDimensional (IntermediateField.adjoin k (Set.range v)) F := fd
  have result := fourierPhase_independentCoordinate v ind t
    (Nat.not_dvd_of_pos_of_lt Module.finrank_pos (bound.trans_lt hp)) nz c
  simpa only [v,mark] using result

end DimensionGrowth
