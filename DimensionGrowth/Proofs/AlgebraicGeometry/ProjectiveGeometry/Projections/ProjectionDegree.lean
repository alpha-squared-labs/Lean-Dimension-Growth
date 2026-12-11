/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionBirational
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! The Hilbert function of the projected ring is bounded by that of the
original ring. A nonzero homogeneous part of a conductor bounds the
original Hilbert function by a fixed translate of the projected one. -/

public noncomputable section
open MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth

@[expose] def projectionMap {k : Type*} [Field k] {n m : ℕ} (I : Ideal (Poly k n))
    (A : Matrix (Fin m) (Fin n) ℤ) : Poly k m →ₐ[k] (Poly k n ⧸ I) :=
  (Ideal.Quotient.mkₐ k I).comp (aeval (projectionForms (k := k) A))

theorem projectionMap_range {k : Type*} [Field k] {n m : ℕ} (I : Ideal (Poly k n))
    (A : Matrix (Fin m) (Fin n) ℤ) :
    (projectionMap I A).range = projectionAlgebra I (projectionForms A) := by
  rw [projectionAlgebra,Algebra.adjoin_range_eq_range_aeval]
  congr 1
  ext i
  simp [projectionMap]

private theorem subst_hom {k : Type*} [Field k] {n m t : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) {f : Poly k m} (hf : f.IsHomogeneous t) :
    (aeval (projectionForms (k := k) A) f).IsHomogeneous t := by
  simpa using hf.aeval (projectionForms A) (projectionForms_hom A)

private theorem subst_component {k : Type*} [Field k] {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (t : ℕ) (f : Poly k m) :
    homogeneousComponent t (aeval (projectionForms (k := k) A) f) =
      aeval (projectionForms A) (homogeneousComponent t f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial a c =>
    have h := isHomogeneous_monomial c (rfl : a.degree = a.degree)
    rw [homogeneousComponent_of_mem (subst_hom A h),homogeneousComponent_of_mem h]
    split_ifs <;> simp
  | add f g hf hg => simp only [map_add,hf,hg]

private theorem quotient_component_eq {k : Type*} [Field k] {n : ℕ} {I : Ideal (Poly k n)}
    (hom : ∀ f ∈ I, ∀ t : ℕ, homogeneousComponent t f ∈ I) (t : ℕ) {f g : Poly k n}
    (eq : Ideal.Quotient.mk I f = Ideal.Quotient.mk I g) :
    Ideal.Quotient.mk I (homogeneousComponent t f) = Ideal.Quotient.mk I (homogeneousComponent t g) := by
  rw [Ideal.Quotient.eq] at eq ⊢
  simpa only [map_sub] using hom _ eq t

private def projectedPiece {k : Type*} [Field k] {n m : ℕ} (I : Ideal (Poly k n))
    (A : Matrix (Fin m) (Fin n) ℤ) (t : ℕ) : Submodule k (Poly k n ⧸ I) :=
  (homogeneousSubmodule (Fin m) k t).map (projectionMap I A).toLinearMap

private theorem projectedPiece_finrank {k : Type*} [Field k] {n m : ℕ} (I : Ideal (Poly k n))
    (A : Matrix (Fin m) (Fin n) ℤ) (t : ℕ) :
    Module.finrank k (projectedPiece I A t) = hilbertFunction (RingHom.ker (projectionMap I A)) t := by
  let ψ := projectionMap I A
  let P := RingHom.ker ψ.toRingHom
  let f := Ideal.kerLiftAlg ψ
  let U := (homogeneousSubmodule (Fin m) k t).map (Ideal.Quotient.mkₐ k P).toLinearMap
  have eq : U.map f.toLinearMap = projectedPiece I A t := by
    ext z
    constructor
    · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
      exact ⟨g,hg,rfl⟩
    · rintro ⟨g,hg,rfl⟩
      exact ⟨Ideal.Quotient.mk P g,⟨g,hg,rfl⟩,rfl⟩
  let e : U ≃ₗ[k] U.map f.toLinearMap := Submodule.equivMapOfInjective f.toLinearMap (Ideal.kerLiftAlg_injective ψ) U
  change Module.finrank k (projectedPiece I A t) = Module.finrank k U
  rw [← eq]
  exact e.finrank_eq.symm

/-- A finite birational projection has the same leading Hilbert
coefficient in the original total grading, even when its fibres are ramified. -/
theorem projection_hilbert_bounds {k : Type*} [Field k] {n m : ℕ} (I : Ideal (Poly k n))
    (hi : IsProjectiveIdeal I) (A : Matrix (Fin m) (Fin n) ℤ)
    (cond : ∃ b : projectionAlgebra I (projectionForms A), b ≠ 0 ∧ ∀ r : Poly k n ⧸ I,
      b.val * r ∈ projectionAlgebra I (projectionForms A)) :
    ∃ s : ℕ, ∀ t : ℕ,
      let P := RingHom.ker (projectionMap I A)
      hilbertFunction P t ≤ hilbertFunction I t ∧ hilbertFunction I t ≤ hilbertFunction P (s+t) := by
  classical
  let : I.IsPrime := hi.2.1
  let ψ := projectionMap I A
  let q := Ideal.Quotient.mkₐ k I
  let sub := aeval (R := k) (projectionForms (k := k) A)
  let U (t : ℕ) := (homogeneousSubmodule (Fin n) k t).map q.toLinearMap
  rw [← projectionMap_range] at cond
  obtain ⟨b,nb,hb⟩ := cond
  obtain ⟨H,hH⟩ := b.property
  have somePart : ∃ s : ℕ, ψ (homogeneousComponent s H) ≠ 0 := by
    by_contra! h
    apply nb
    apply Subtype.ext
    change b.val = 0
    rw [← hH,← sum_homogeneousComponent H,map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ h i
  obtain ⟨s,ns⟩ := somePart
  let z := ψ (homogeneousComponent s H)
  refine ⟨s,fun t ↦ ?_⟩
  dsimp only
  rw [← projectedPiece_finrank,← projectedPiece_finrank]
  have lower : projectedPiece I A t ≤ U t := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨sub f,subst_hom A hf,rfl⟩
  have upper (v : U t) : z * v.val ∈ projectedPiece I A (s+t) := by
    obtain ⟨f,hf,rep⟩ := v.property
    obtain ⟨g,hg⟩ := hb (q f)
    have eq : q (sub g) = q (sub H * f) := by rw [map_mul]; exact hg.trans (congrArg (· * q f) hH.symm)
    have e := quotient_component_eq hi.1 (s+t) eq
    rw [subst_component,component_mul_form hf,ite_eq_left (Nat.le_add_left t s),Nat.add_sub_cancel,
      subst_component,map_mul] at e
    exact ⟨_,homogeneousComponent_mem _ _,e.trans (congrArg (z * ·) rep)⟩
  let μ : U t →ₗ[k] projectedPiece I A (s+t) :=
    ((LinearMap.mulLeft k z).comp (U t).subtype).codRestrict _ upper
  have inj : Function.Injective μ := fun a b h ↦ Subtype.ext (mul_left_cancel₀ ns (congrArg Subtype.val h))
  let : Module.Finite k (projectedPiece I A (s+t)) := inferInstanceAs
    (Module.Finite k ((homogeneousSubmodule (Fin m) k (s+t)).map ψ.toLinearMap))
  let : Module.Finite k (U t) := inferInstanceAs
    (Module.Finite k ((homogeneousSubmodule (Fin n) k t).map q.toLinearMap))
  exact ⟨Submodule.finrank_mono lower,LinearMap.finrank_le_finrank_of_injective inj⟩

/-- Compare eventual Hilbert polynomials across a fixed shift in the
argument. Translation preserves the leading coefficient in every degree. -/
theorem degree_le_of_hilbert_shift {k : Type*} [Field k] {n m d a b s : ℕ}
    {I : Ideal (Poly k n)} {J : Ideal (Poly k m)} (di : DimDegree I d a) (dj : DimDegree J d b)
    (bound : ∀ t : ℕ, hilbertFunction I t ≤ hilbertFunction J (s+t)) : a ≤ b := by
  obtain ⟨P,np,dp,lp,T,pt⟩ := di
  obtain ⟨Q,nq,dq,lq,U,qt⟩ := dj
  let S := Q.comp (Polynomial.X + Polynomial.C (s:ℚ))
  have ds : S.natDegree = d := by dsimp only [S]; rw [Polynomial.natDegree_comp,Polynomial.natDegree_X_add_C,mul_one,dq]
  have ls : S.leadingCoeff = Q.leadingCoeff := by
    dsimp only [S]
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; decide),
      (Polynomial.monic_X_add_C (s:ℚ)).leadingCoeff,one_pow,mul_one]
  have ns : S ≠ 0 := fun h ↦ (Polynomial.leadingCoeff_ne_zero.mpr nq) (ls ▸ (h ▸ Polynomial.leadingCoeff_zero))
  by_contra! bad
  have lc : S.leadingCoeff < P.leadingCoeff := by
    rw [ls]
    apply lt_of_mul_lt_mul_right (a := (d.factorial:ℚ))
    · rw [lp,lq]; exact_mod_cast bad
    · positivity
  have eq : P.degree = S.degree := by rw [Polynomial.degree_eq_natDegree np,Polynomial.degree_eq_natDegree ns,dp,ds]
  have pos : 0 < (P-S).leadingCoeff := by rw [Polynomial.leadingCoeff_sub_of_degree_eq eq lc.ne',sub_pos]; exact lc
  obtain ⟨t,ht,v⟩ := ((Filter.eventually_ge_atTop (max T U)).and (eventually_pos_eval_nat _ pos)).exists
  rw [Polynomial.eval_sub,sub_pos,pt t ((le_max_left ..).trans ht)] at v
  have ev : S.eval (t:ℚ) = hilbertFunction J (s+t) := by
    simpa only [S,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,Nat.cast_add,add_comm]
      using qt (s+t) (by omega)
  rw [ev] at v
  exact (bound t).not_gt (by exact_mod_cast v)

/-- A coordinate algebra embedded in a geometrically integral algebra
remains a domain after scalar extension. -/
theorem coordinateKernel_geometric {k : Type*} [Field k] {n m : ℕ} (I : Ideal (Poly k n))
    (geom : primeGeometric I) (ψ : Poly k m →ₐ[k] (Poly k n ⧸ I)) :
    primeGeometric (RingHom.ker ψ.toRingHom) := by
  let E := Alg k
  let R := Poly k n ⧸ I
  let P := RingHom.ker ψ.toRingHom
  let S := Poly k m ⧸ P
  let f : S →ₐ[k] R := Ideal.kerLiftAlg ψ
  let source := coneQuotientBaseChange (E := E) I
  let target := coneQuotientBaseChange (E := E) P
  let : (I.map (MvPolynomial.map (algebraMap k E))).IsPrime := geom
  let : IsDomain (E ⊗[k] R) := source.toMulEquiv.isDomain _
  let lift : E ⊗[k] S →ₐ[k] E ⊗[k] R := Algebra.TensorProduct.map (AlgHom.id k E) f
  have inj : Function.Injective lift := TensorProduct.map_injective_of_flat_flat
    (AlgHom.id k E).toLinearMap f.toLinearMap Function.injective_id (Ideal.kerLiftAlg_injective ψ)
  let : IsDomain (E ⊗[k] S) := Function.Injective.isDomain lift.toRingHom inj
  exact (Ideal.Quotient.isDomain_iff_prime _).mp (target.symm.toMulEquiv.isDomain _)

theorem projectionKernel_geometric {k : Type*} [Field k] {n m : ℕ} (I : Ideal (Poly k n))
    (geom : primeGeometric I) (A : Matrix (Fin m) (Fin n) ℤ) :
    primeGeometric (RingHom.ker (projectionMap I A)) :=
  coordinateKernel_geometric I geom (projectionMap I A)

/-- The image of a finite projection into projective (d+1)-space has a
principal prime homogeneous ideal. A conductor forces its generator to
have the original embedded degree, including for singular sources. -/
theorem finiteProjection_equation {k : Type*} [Field k] {n d δ : ℕ}
    (I : Ideal (Poly k n)) (hi : IsProjectiveIdeal I) (geom : primeGeometric I) (degree : DimDegree I d δ)
    (A : Matrix (Fin (d+2)) (Fin n) ℤ)
    (fin : Module.Finite (projectionAlgebra I (projectionForms A)) (Poly k n ⧸ I))
    (cond : ∃ b : projectionAlgebra I (projectionForms A), b ≠ 0 ∧ ∀ r : Poly k n ⧸ I,
      b.val * r ∈ projectionAlgebra I (projectionForms A)) :
    ∃ G : Poly k (d+2), RingHom.ker (projectionMap I A) = Ideal.span {G} ∧ geoForm δ G := by
  classical
  let : I.IsPrime := hi.2.1
  let R := Poly k n ⧸ I
  let ψ := projectionMap I A
  let P := RingHom.ker ψ.toRingHom
  let : P.IsPrime := RingHom.ker_isPrime ψ.toRingHom
  let : Module.Finite ψ.range R := (projectionMap_range I A).symm ▸ fin
  let : Algebra.IsIntegral ψ.range R := Algebra.IsIntegral.of_finite _ _
  have dim : ringKrullDim (Poly k (d+2) ⧸ P) = ↑(d+1) := by
    exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange ψ).toRingEquiv).trans
      ((dimension_eq_of_integral_extension (R := ψ.range) (A := R)).symm.trans (coneDimension_of_dimDegree I hi degree))
  have ambient : ringKrullDim (Poly k (d+2)) = ↑(d+2) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin]
  have nb : P ≠ ⊥ := by
    intro h
    rw [h,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),ambient] at dim
    have : d+2 = d+1 := by exact_mod_cast dim
    omega
  obtain ⟨G,hG,prime⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (inferInstance : P.IsPrime) nb
  let J := Ideal.span {G}
  let : J.IsPrime := (Ideal.span_singleton_prime prime.ne_zero).mpr prime
  have le : J ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr hG
  have idealEq : J = P := by
    by_contra ne
    obtain ⟨g,hp,hj⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne le ne)
    have ng : Ideal.Quotient.mk J g ≠ 0 := fun h ↦ hj (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have one := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor le) (Ideal.Quotient.factor_surjective le)
      (mem_nonZeroDivisors_of_ne_zero ng)
      (show Ideal.Quotient.factor le (Ideal.Quotient.mk J g) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp)
    have two := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero prime.ne_zero)
    have h : ringKrullDim (Poly k (d+2) ⧸ P) + 1 + 1 ≤ ringKrullDim (Poly k (d+2)) :=
      (add_le_add_left one 1).trans two
    rw [dim,ambient] at h
    have : d+1+1+1 ≤ d+2 := by exact_mod_cast h
    omega
  have homogeneous (f : Poly k (d+2)) (hf : f ∈ P) (t : ℕ) : homogeneousComponent t f ∈ P := by
    change Ideal.Quotient.mk I (aeval (projectionForms (k := k) A) (homogeneousComponent t f)) = 0
    rw [← subst_component,Ideal.Quotient.eq_zero_iff_mem]
    exact hi.1 _ (Ideal.Quotient.eq_zero_iff_mem.mp hf) t
  have homG : G.IsHomogeneous G.totalDegree := by
    have zero (j : ℕ) (hj : j < G.totalDegree) : homogeneousComponent j G = 0 := by
      by_contra nz
      have div := Ideal.mem_span_singleton.mp (idealEq.symm ▸ homogeneous G hG j : homogeneousComponent j G ∈ J)
      exact hj.not_ge ((totalDegree_le_of_dvd_of_isDomain div nz).trans (homogeneousComponent_isHomogeneous j G).totalDegree_le)
    have eq := sum_homogeneousComponent G
    rw [Finset.sum_range_succ,Finset.sum_eq_zero (fun j hj ↦ zero j (Finset.mem_range.mp hj)),zero_add] at eq
    exact (congrArg (fun f : Poly k (d+2) ↦ f.IsHomogeneous G.totalDegree) eq).mp
      (homogeneousComponent_isHomogeneous G.totalDegree G)
  have pos : 0 < G.totalDegree := by
    by_contra! h
    have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    have nz : G.coeff 0 ≠ 0 := fun hz ↦ prime.ne_zero (by rw [eq,hz,map_zero])
    apply prime.not_isUnit
    rw [eq]
    exact (isUnit_iff_ne_zero.mpr nz).map C
  have imageDeg : DimDegree P d G.totalDegree := by rw [← idealEq]; exact hypersurface_dimDegree homG prime.ne_zero pos
  obtain ⟨s,bounds⟩ := projection_hilbert_bounds I hi A cond
  have same : G.totalDegree = δ := (degree_le_of_hilbert_shift (s := 0) imageDeg degree
    (fun t ↦ by rw [Nat.zero_add]; exact (bounds t).1)).antisymm
      (degree_le_of_hilbert_shift degree imageDeg (fun t ↦ (bounds t).2))
  have gprime := projectionKernel_geometric I geom A
  change (P.map (MvPolynomial.map (algebraMap k (Alg k)))).IsPrime at gprime
  rw [← idealEq,show J = Ideal.span {G} from rfl,Ideal.map_span,Set.image_singleton] at gprime
  have ng : geometric G ≠ 0 := (map_ne_zero_iff _ (map_injective _ (algebraMap k (Alg k)).injective)).mpr prime.ne_zero
  exact ⟨G,idealEq.symm,same ▸ homG,((Ideal.span_singleton_prime ng).mp gprime).irreducible⟩

end DimensionGrowth
