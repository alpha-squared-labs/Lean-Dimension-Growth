/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionHilbert
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierExteriorLinearParameters
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! A projective irreducible variety of degree δ admits an affine equation
of degree at most δ separating it from every given point of its complement. -/
public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {n d δ m : ℕ}

private theorem imageHypersurface (P : Ideal (Poly k (d+2))) [P.IsPrime]
    (dim : ringKrullDim (Poly k (d+2) ⧸ P) = ↑(d+1))
    (homogeneous : ∀ f ∈ P, ∀ t, homogeneousComponent t f ∈ P) :
    ∃ G : Poly k (d+2), P=Ideal.span {G} ∧ G.IsHomogeneous G.totalDegree ∧ DimDegree P d G.totalDegree := by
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
  exact ⟨G,idealEq.symm,homG,imageDeg⟩

private theorem compositeComponent (L : Fin m → Poly k n) (lin : ∀ i, (L i).IsHomogeneous 1)
    (t : ℕ) (f : Poly k m) :
    homogeneousComponent t (aeval L f) = aeval L (homogeneousComponent t f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial a c =>
    have h := isHomogeneous_monomial c (rfl : a.degree = a.degree)
    have image : (aeval L (monomial a c)).IsHomogeneous a.degree := by simpa using h.aeval L lin
    rw [homogeneousComponent_of_mem image,homogeneousComponent_of_mem h]
    split_ifs <;> simp
  | add f g hf hg => simp only [map_add,hf,hg]

variable [IsAlgClosed k]
private theorem liftImagePoint {I : Ideal (Poly k n)} [I.IsPrime] (L : Fin m → Poly k n)
    (ψ : Poly k m →ₐ[k] Poly k n ⧸ I) (fac : ψ = (Ideal.Quotient.mkₐ k I).comp (aeval L))
    [Module.Finite ψ.range (Poly k n ⧸ I)] (z : Vec k m) (hz : z ∈ zeroLocus k (RingHom.ker ψ.toRingHom)) :
    ∃ y ∈ zeroLocus k I, ∀ i,eval y (L i)=z i := by
  let q := Ideal.Quotient.mkₐ k I
  let P := RingHom.ker ψ.toRingHom
  let e := Ideal.quotientKerEquivRange ψ
  let zbar := Ideal.Quotient.liftₐ P (aeval (R:=k) z) hz
  let v := zbar.comp e.symm.toAlgHom
  have val (p : Poly k m) : v (ψ.rangeRestrict p) = aeval z p := by
    have rep : e.symm (ψ.rangeRestrict p) = Ideal.Quotient.mk P p := e.injective (by rw [AlgEquiv.apply_symm_apply]; rfl)
    change zbar (e.symm _) = _
    rw [rep]; rfl
  obtain ⟨f,agrees⟩ := lift_projection_point ψ.range v
  let y (i : Fin n) := f (q (X i))
  have eq : aeval (R:=k) y = f.comp q := by ext i; simp [y]
  have hy : y ∈ zeroLocus k I := fun p hp ↦ (DFunLike.congr_fun eq p).trans (by
    change f (q p) = 0; rw [show q p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero])
  refine ⟨y,hy,fun i ↦ ?_⟩
  have h := (agrees (ψ.rangeRestrict (X i))).trans ((val (X i)).trans (aeval_X _ _))
  change f (ψ (X i)) = z i at h
  rw [fac,AlgHom.comp_apply,aeval_X] at h
  exact (DFunLike.congr_fun eq (L i)).trans h

/-- On the first affine chart, for each individual exterior point there is
a separating equation of degree bounded by the variety's embedded degree,
uniformly in the algebraically closed field and its characteristic. -/
theorem projectiveChart_degreeSeparator (I : Ideal (Poly k (n+1))) (pr : IsProjectiveIdeal I)
    (degree : DimDegree I d δ) (x : Vec k n) (out : Fin.cons 1 x ∉ zeroLocus k I) :
    ∃ F : Poly k n, (∀ y, Fin.cons 1 y ∈ zeroLocus k I → eval y F=0) ∧ F.totalDegree ≤ δ ∧ eval x F ≠ 0 := by
  obtain ⟨L,lin,centre⟩ := exteriorPoint_linearParameters x I pr degree out
  let q := Ideal.Quotient.mkₐ k I
  let M : Fin (d+2) → Poly k (n+1) := Fin.cons (X 0) L
  let sub := aeval (R:=k) M
  let ψ := q.comp sub
  let P := RingHom.ker ψ.toRingHom
  let : I.IsPrime := pr.2.1
  let : P.IsPrime := RingHom.ker_isPrime ψ.toRingHom
  have linear (i : Fin (d+2)) : (M i).IsHomogeneous 1 := Fin.cases (isHomogeneous_X k 0) (fun j ↦ (lin j).1) i
  have fin := finite_of_projectionCentre (E:=k) I pr.1 M linear (fun y on hy ↦ centre y on (fun i ↦ hy i.succ))
  have rangeEq : ψ.range = projectionAlgebra I M := by
    rw [projectionAlgebra,Algebra.adjoin_range_eq_range_aeval]
    congr 1
    ext i
    simp [ψ,sub,q]
  let : Module.Finite ψ.range (Poly k (n+1) ⧸ I) := rangeEq.symm ▸ fin
  let : Algebra.IsIntegral ψ.range (Poly k (n+1) ⧸ I) := Algebra.IsIntegral.of_finite _ _
  have dim : ringKrullDim (Poly k (d+2) ⧸ P) = ↑(d+1) :=
    (ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange ψ).toRingEquiv).trans
      ((dimension_eq_of_integral_extension (R:=ψ.range) (A:=Poly k (n+1) ⧸ I)).symm.trans (coneDimension_of_dimDegree I pr degree))
  have homogeneous (f : Poly k (d+2)) (hf : f ∈ P) (t : ℕ) : homogeneousComponent t f ∈ P := by
    change Ideal.Quotient.mk I (aeval M (homogeneousComponent t f)) = 0
    rw [← compositeComponent M linear,Ideal.Quotient.eq_zero_iff_mem]
    exact pr.1 _ (Ideal.Quotient.eq_zero_iff_mem.mp hf) t
  obtain ⟨G,kernel,hom,imageDeg⟩ := imageHypersurface P dim homogeneous
  have cap : G.totalDegree ≤ δ := by
    apply degree_le_of_hilbert_shift (s:=0) imageDeg degree
    intro t
    rw [Nat.zero_add,hilbertFunction_ker_map_eq ψ]
    have : Module.Finite k ((homogeneousSubmodule (Fin (n+1)) k t).map q.toLinearMap) := Module.Finite.map _ _
    apply Submodule.finrank_mono
    rintro _ ⟨f,hf,rfl⟩
    refine ⟨sub f,?_,rfl⟩
    change (aeval M f).IsHomogeneous t
    simpa only [one_mul,mul_one] using (show f.IsHomogeneous t from hf).aeval M linear
  let h := sub G
  have belongs : h ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (show G ∈ P from kernel ▸ Ideal.subset_span (Set.mem_singleton G))
  have hh : h.IsHomogeneous G.totalDegree := by simpa [h,sub] using hom.aeval M linear
  let z : Vec k (d+2) := fun i ↦ eval (Fin.cons 1 x) (M i)
  have hz : z ∉ zeroLocus k P := by
    intro inside
    obtain ⟨y,on,agree⟩ := liftImagePoint M ψ rfl z inside
    have zero : y=0 := centre y on (fun i ↦ (agree i.succ).trans (lin i).2)
    have head : y 0 = 1 := by simpa [M,z] using agree 0
    simp [zero] at head
  have val (w : Vec k n) : eval w (aeval (R:=k) (Fin.cons 1 X) h) = eval (Fin.cons 1 w) h := by
    have eq : (aeval (R:=k) w).comp (aeval (R:=k) (Fin.cons 1 (X : Fin n → Poly k n))) = aeval (Fin.cons 1 w) := by
      ext i
      cases i using Fin.cases <;> simp
    exact DFunLike.congr_fun eq h
  have coord : eval (Fin.cons 1 x) h = eval z G := by
    have eq : (aeval (R:=k) (Fin.cons 1 x)).comp sub = aeval z := by ext i; simp [z,sub,aeval_eq_eval]
    exact DFunLike.congr_fun eq G
  refine ⟨aeval (R:=k) (Fin.cons 1 X) h,fun w hw ↦ (val w).trans (hw h belongs),?_,?_⟩
  · let coeff : Fin (n+1) → Poly k n := Fin.cons 1 X
    have deg (i : Fin (n+1)) : (coeff i).totalDegree ≤ 1 := by
      cases i using Fin.cases <;> simp [coeff]
    exact (MvPolynomial.totalDegree_aeval_le (D:=1) h (fun i _ ↦ deg i)).trans
      (by simpa only [Nat.mul_one] using hh.totalDegree_le.trans cap)
  · rw [val,coord]
    intro bad
    apply hz
    rw [kernel,zeroLocus_span]
    rintro _ (rfl : _ = G)
    exact bad

end DimensionGrowth.Fourier
