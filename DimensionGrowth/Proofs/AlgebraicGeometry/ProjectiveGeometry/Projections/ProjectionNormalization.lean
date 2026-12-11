/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionCentre
import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.BoundaryGeneration
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import TauCeti.RingTheory.IntegralClosure.ExtendAlgHom

/-! The homogeneous coordinate ring is finite over linear parameters with
no projective base point. Coordinate integrality gives finiteness of every
geometric fibre, also at special values of the parameters. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

@[expose] def projectionAlgebra {k : Type*} [Field k] {n m : ℕ} (I : Ideal (Poly k n))
    (L : Fin m → Poly k n) : Subalgebra k (Poly k n ⧸ I) :=
  Algebra.adjoin k (Set.range fun i ↦ Ideal.Quotient.mkₐ k I (L i))

/-- Powers of every coordinate in the parameter ideal give a finite
set of module generators over the coefficient field itself. -/
theorem finite_of_parameter_powers {k : Type*} [Field k] {n m : ℕ}
    (I : Ideal (Poly k n)) (hom : ∀ f ∈ I, ∀ t : ℕ, homogeneousComponent t f ∈ I)
    (L : Fin m → Poly k n) (hl : ∀ i, (L i).IsHomogeneous 1)
    (powers : ∀ i : Fin n, ∃ e : ℕ, X i ^ e ∈ I ⊔ Ideal.span (Set.range L)) :
    Module.Finite (projectionAlgebra I L) (Poly k n ⧸ I) := by
  classical
  let J := I ⊔ Ideal.span (Set.range L)
  obtain ⟨D,high⟩ := highPieces_of_coordinatePowers J powers
  let B := projectionAlgebra I L
  let q := Ideal.Quotient.mkₐ k I
  let U := restrictTotalDegree (Fin n) k D
  let W := Submodule.span B (U.map q.toLinearMap : Set (Poly k n ⧸ I))
  have fg : W.FG := ((Module.Finite.iff_fg.mp (inferInstance : Module.Finite k U)).map q.toLinearMap).span
  have gen i : q (L i) ∈ B := Algebra.subset_adjoin (Set.mem_range_self i)
  have pieces (t : ℕ) (f : Poly k n) (hf : f.IsHomogeneous t) : q f ∈ W := by
    induction t using Nat.strong_induction_on generalizing f with
    | ind t ih =>
      by_cases ht : t ≤ D
      · exact Submodule.subset_span ⟨f,(mem_restrictTotalDegree _ _ _).mpr (hf.totalDegree_le.trans ht),rfl⟩
      obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp (high t (by omega) f hf)
      obtain ⟨a,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hv
      have part := congrArg (homogeneousComponent t) eq
      rw [map_add,map_sum,homogeneousComponent_eq_self hf] at part
      have term (i) : homogeneousComponent t (a i * L i) = homogeneousComponent (t-1) (a i) * L i :=
        weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right (hl i) (by omega)
      simp only [term] at part
      rw [← part,map_add,map_sum,show q (homogeneousComponent t u) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (hom u hu t),zero_add]
      apply W.sum_mem
      intro i _
      rw [map_mul,mul_comm]
      exact W.smul_mem (⟨q (L i),gen i⟩ : B) (ih _ (by omega) _ (homogeneousComponent_isHomogeneous _ _))
  have top : W = ⊤ := top_unique (by
    intro a _
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    change q f ∈ W
    rw [← sum_homogeneousComponent f,map_sum]
    exact W.sum_mem fun t _ ↦ pieces t _ (homogeneousComponent_isHomogeneous t f))
  exact ⟨top ▸ fg⟩

/-- The quotient has a finite set of homogeneous generators as a module
over the linear parameters. Their degrees need not be chosen uniformly. -/
theorem finite_of_projectionCentre {k E : Type*} [Field k] [Field E] [Algebra k E] [IsAlgClosed E] {n m : ℕ}
    (I : Ideal (Poly k n)) (hom : ∀ f ∈ I, ∀ t : ℕ, homogeneousComponent t f ∈ I)
    (L : Fin m → Poly k n) (hl : ∀ i, (L i).IsHomogeneous 1)
    (centre : ∀ x ∈ zeroLocus E I, (∀ i, aeval x (L i) = 0) → x = 0) :
    Module.Finite (projectionAlgebra I L) (Poly k n ⧸ I) := by
  let J := I ⊔ Ideal.span (Set.range L)
  apply finite_of_parameter_powers I hom L hl
  intro i
  change X i ∈ J.radical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := E)]
  intro x hx
  have eq : x = 0 := centre x (zeroLocus_anti_mono (show I ≤ J from le_sup_left) hx)
    (fun j ↦ hx _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self j))))
  simp [eq]

/-- A monic equation for each source coordinate specializes to the same
monic equation throughout a parameter fibre. -/
theorem projectionAlgebra_finite_fibre {k E : Type*} [Field k] [Field E] [Algebra k E] {n m : ℕ}
    (I : Ideal (Poly k n)) (L : Fin m → Poly k n)
    (finite : Module.Finite (projectionAlgebra I L) (Poly k n ⧸ I)) (y : Vec E m) :
    {x ∈ zeroLocus E I | ∀ i, aeval x (L i) = y i}.Finite := by
  classical
  let B := projectionAlgebra I L
  let R := Poly k n ⧸ I
  let S := {x ∈ zeroLocus E I | ∀ i, aeval x (L i) = y i}
  change S.Finite
  rcases S.eq_empty_or_nonempty with h | ⟨z,hz⟩
  · rw [h]; exact Set.finite_empty
  let φ (u : S) : R →ₐ[k] E := Ideal.Quotient.liftₐ I (aeval u.val) (fun g hg ↦ u.property.1 g hg)
  let base : S := ⟨z,hz⟩
  have agree (u : S) (b : B) : φ u b.val = φ base b.val := by
    apply (AlgHom.eqOn_adjoin_iff (φ := φ u) (ψ := φ base) (s := Set.range fun i ↦ Ideal.Quotient.mkₐ k I (L i))).mpr ?_ b.property
    rintro _ ⟨i,rfl⟩
    exact (u.property.2 i).trans (hz.2 i).symm
  have coord (i : Fin n) : ((fun x : Vec E n ↦ x i) '' S).Finite := by
    let x := Ideal.Quotient.mk I (X i)
    let : Module.Finite B R := finite
    have integral : IsIntegral B (x : R) := IsIntegral.of_finite (R := B) (B := R) x
    obtain ⟨p,hp,root⟩ := integral
    let coeff := (φ base).toRingHom.comp (algebraMap B R)
    let g := p.map coeff
    have ng : g ≠ 0 := (hp.map coeff).ne_zero
    refine g.roots.toFinset.finite_toSet.subset ?_
    rintro _ ⟨u,hu,rfl⟩
    let w : S := ⟨u,hu⟩
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots ng).mpr
    have comp : (algebraMap E E).comp coeff = (φ w).toRingHom.comp (algebraMap B R) := by
      ext b
      exact (agree w b).symm
    have e := Polynomial.map_aeval_eq_aeval_map comp p x
    change Polynomial.aeval x p = 0 at root
    rw [root,map_zero] at e
    have ex : (φ w).toRingHom x = u i := by
      change aeval (R := k) u (X i) = _
      exact aeval_X _ _
    rw [ex] at e
    change g.eval (u i) = 0
    simpa only [g,Polynomial.aeval_def,Polynomial.eval₂_id,Algebra.algebraMap_self] using e.symm
  exact (Set.Finite.pi' coord).subset (fun x hx i ↦ ⟨x,hx,rfl⟩)

/-- A finite set of d+1 linear parameters for a projective d-fold is a
transcendence basis of its affine cone coordinate ring. -/
theorem finiteProjection_parameters {k : Type*} [Field k] {n d δ : ℕ}
    (I : Ideal (Poly k n)) (hi : IsProjectiveIdeal I) (degree : DimDegree I d δ)
    (L : Fin (d+1) → Poly k n) (finite : Module.Finite (projectionAlgebra I L) (Poly k n ⧸ I)) :
    IsTranscendenceBasis k (fun i ↦ Ideal.Quotient.mkₐ k I (L i)) := by
  let : I.IsPrime := hi.2.1
  let B := projectionAlgebra I L
  let R := Poly k n ⧸ I
  let : Module.Finite B R := finite
  let : Algebra.IsIntegral B R := Algebra.IsIntegral.of_finite B R
  have alg : Algebra.IsAlgebraic B R := Algebra.IsIntegral.isAlgebraic
  obtain ⟨r,a,dim,ind⟩ := independent_projective_coordinates I
  have eq : r = d+1 := by exact_mod_cast dim.symm.trans (coneDimension_of_dimDegree I hi degree)
  subst r
  let : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun i ↦ Ideal.Quotient.mkₐ k I (L i)))
      (Poly k n ⧸ I) := alg
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k _ ind.lift_cardinalMk_le_trdeg

/-- Every geometric value of an independent set of finite parameters is
attained on the cone. Lying over extends the prescribed point of the
polynomial parameter algebra to the coordinate ring. -/
theorem finiteProjection_parameters_surjective {k : Type*} [Field k] [IsAlgClosed k] {n m : ℕ}
    (I : Ideal (Poly k n)) (L : Fin m → Poly k n)
    (finite : Module.Finite (projectionAlgebra I L) (Poly k n ⧸ I))
    (ind : AlgebraicIndependent k (fun i ↦ Ideal.Quotient.mkₐ k I (L i))) (y : Vec k m) :
    ∃ x ∈ zeroLocus k I, ∀ i, eval x (L i) = y i := by
  let R := Poly k n ⧸ I
  let B := projectionAlgebra I L
  let q := Ideal.Quotient.mkₐ k I
  let : Module.Finite B R := finite
  let : Algebra.IsIntegral B R := Algebra.IsIntegral.of_finite B R
  let ev : B →ₐ[k] k := (aeval y).comp ind.repr
  obtain ⟨φ,agrees⟩ := TauCeti.exists_algHom_comp_toAlgHom_eq (S := R) ev
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (show Function.Injective (algebraMap B R) from
          Subtype.val_injective)]; exact bot_le)
  let x (j : Fin n) := φ (q (X j))
  have eval_eq : aeval (R := k) x = φ.comp q := by ext j; simp [x]
  refine ⟨x,fun p hp ↦ (DFunLike.congr_fun eval_eq p).trans (by
    change φ (Ideal.Quotient.mk I p) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]),?_⟩
  intro i
  let b := ind.aevalEquiv (X i)
  have val : (b : R) = q (L i) := (ind.algebraMap_aevalEquiv (X i)).trans (aeval_X _ _)
  have e := DFunLike.congr_fun agrees b
  change φ (b : R) = ev b at e
  change aeval (R := k) x (L i) = _
  rw [eval_eq,AlgHom.comp_apply,← val,e]
  change aeval y (ind.aevalEquiv.symm (ind.aevalEquiv (X i))) = y i
  rw [AlgEquiv.symm_apply_apply,aeval_X]

/-- A bounded integral system of d+1 parameters has finite geometric
fibres of cardinality at most δ over every nonzero value. -/
theorem boundedFiniteProjection {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n d δ : ℕ}
    (I : Ideal (Poly k n)) (hi : IsProjectiveIdeal I) (degree : DimDegree I d δ) (pos : 0 < δ) :
    ∃ A : Matrix (Fin (d+1)) (Fin n) ℤ, (∀ i j, (A i j).natAbs ≤ δ) ∧
      (∀ x ∈ zeroLocus k I, intMap A x = 0 → x = 0) ∧
      Module.Finite (projectionAlgebra I (fun i ↦ linForm (fun j ↦ (A i j:k)))) (Poly k n ⧸ I) ∧
      (∀ y : Vec k (d+1), ∃ x ∈ zeroLocus k I, intMap A x = y) ∧
      ∀ y : Vec k (d+1), (zeroLocus k I ∩ (intMap A ⁻¹' {y})).Finite ∧
        (y ≠ 0 → (zeroLocus k I ∩ (intMap A ⁻¹' {y})).ncard ≤ δ) := by
  obtain ⟨A,entries,centre⟩ := boundedProjectionCentre I hi degree pos
  let L (i : Fin (d+1)) := linForm (fun j ↦ (A i j:k))
  have linear (i) : (L i).IsHomogeneous 1 := (homogeneousSubmodule (Fin n) k 1).sum_mem fun j _ ↦
    (isHomogeneous_X k j).C_mul _
  have val (x : Vec k n) (i) : eval x (L i) = intMap A x i := by simp [L,linForm,intMap]
  have moduleFinite := finite_of_projectionCentre (E := k) I hi.1 L linear (fun x hx h ↦ centre x hx
    (funext fun i ↦ (val x i).symm.trans (h i)))
  have ind := (finiteProjection_parameters I hi degree L moduleFinite).1
  have onto (y : Vec k (d+1)) : ∃ x ∈ zeroLocus k I, intMap A x = y := by
    obtain ⟨x,hx,value⟩ := finiteProjection_parameters_surjective I L moduleFinite ind y
    exact ⟨x,hx,funext fun i ↦ (val x i).symm.trans (value i)⟩
  refine ⟨A,entries,centre,moduleFinite,onto,fun y ↦ ?_⟩
  have eq : {x ∈ zeroLocus k I | ∀ i, eval x (L i) = y i} = zeroLocus k I ∩ (intMap A ⁻¹' {y}) := by
    ext x; simp only [val,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,funext_iff]
  rw [← eq]
  have fin := projectionAlgebra_finite_fibre I L moduleFinite y
  exact ⟨fin,fun ny ↦ finiteLinearFibre_card I hi degree pos L linear y ny fin⟩

end DimensionGrowth
