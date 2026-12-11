/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeCurves
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionDegree
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionHilbert
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! Linear normality at minimal degree. A finite birational linear
projection preserves dimension and degree. Adding one coordinate to a
minimal-degree image therefore forces a linear relation in the source.
We record the actual linear form in the original tail coordinates. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n d δ : ℕ}

/-- The degree and dimension of a finite birational linear projection
agree for the Hilbert functions of the given embeddings. -/
theorem finiteProjection_sameDimDegree {m : ℕ} (J : Ideal (Poly k n)) (source : IsProjectiveIdeal J)
    (M : Matrix (Fin m) (Fin n) ℤ) (I : Ideal (Poly k m)) (target : IsProjectiveIdeal I)
    (ker : RingHom.ker (projectionMap J M).toRingHom=I) (degree : DimDegree I d δ)
    (finite : Module.Finite (projectionAlgebra J (projectionForms M)) (Poly k n ⧸ J))
    (cond : ∃ b : projectionAlgebra J (projectionForms M), b≠0 ∧ ∀ r : Poly k n ⧸ J,
      b.val*r∈projectionAlgebra J (projectionForms M)) : DimDegree J d δ := by
  let φ := projectionMap J M
  let R := Poly k n ⧸ J
  let : Module.Finite φ.range R := (projectionMap_range J M).symm ▸ finite
  let : Algebra.IsIntegral φ.range R := Algebra.IsIntegral.of_finite _ _
  have dim : ringKrullDim R=ringKrullDim (Poly k m ⧸ I) := by
    rw [←ker]
    exact (dimension_eq_of_integral_extension (R:=φ.range) (A:=R)).trans
      (ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange φ).toRingEquiv).symm
  obtain ⟨s,a,_,deg⟩ := projectiveIdeal_has_dimDegree J source
  have eq : s+1=d+1 := by
    exact_mod_cast (coneDimension_of_dimDegree J source deg).symm.trans (dim.trans (coneDimension_of_dimDegree I target degree))
  obtain rfl : s=d := Nat.succ.inj eq
  obtain ⟨l,h⟩ := projection_hilbert_bounds J source M cond
  have bound (t) : hilbertFunction I t≤hilbertFunction J t ∧ hilbertFunction J t≤hilbertFunction I (l+t) := ker ▸ h t
  have same := (degree_le_of_hilbert_shift deg degree (fun t ↦ (bound t).2)).antisymm
    (degree_le_of_hilbert_shift (s:=0) degree deg (by simpa only [zero_add] using fun t ↦ (bound t).1))
  exact same ▸ deg

/-- A finite birational projection from a space with one extra
coordinate onto a minimal-degree image has degenerate source. -/
theorem minimalDegree_projection_degenerate [IsAlgClosed k] [CharZero k] (J : Ideal (Poly k (n+1)))
    (source : IsProjectiveIdeal J) (M : Matrix (Fin n) (Fin (n+1)) ℤ) (I : Ideal (Poly k n))
    (target : IsProjectiveIdeal I) (ker : RingHom.ker (projectionMap J M).toRingHom=I)
    (degree : DimDegree I d δ) (size : d+δ=n)
    (finite : Module.Finite (projectionAlgebra J (projectionForms M)) (Poly k (n+1) ⧸ J))
    (cond : ∃ b : projectionAlgebra J (projectionForms M), b≠0 ∧ ∀ r : Poly k (n+1) ⧸ J,
      b.val*r∈projectionAlgebra J (projectionForms M)) : Submodule.span k (zeroLocus k J)≠⊤ := by
  intro spans
  have bound := spanningProjective_degree_ge_codimension J source
    (finiteProjection_sameDimDegree J source M I target ker degree finite cond) spans (c:=δ) (by omega)
  omega

/-- If the source cone of a tail projection lies in a hyperplane
and the target spans, the head coordinate itself is a linear form in
the original tail coordinates. -/
theorem projectionTail_linear_of_degenerate [IsAlgClosed k]
    (J : Ideal (Poly k (n+1))) (prime : J.IsPrime) (I : Ideal (Poly k n))
    (ker : RingHom.ker (projectionTailMap J).toRingHom=I) (span : Submodule.span k (zeroLocus k I)=⊤)
    (proper : Submodule.span k (zeroLocus k J)≠⊤) :
    ∃ L : Poly k n,L.IsHomogeneous 1 ∧ Ideal.Quotient.mk J (X 0)=projectionTailMap J L := by
  classical
  obtain ⟨f,nf,kill⟩ := (Submodule.span k (zeroLocus k J)).exists_le_ker_of_lt_top proper.lt_top
  let a := f (Pi.single 0 1)
  let t : Vec k n →ₗ[k] k := f.comp ((Fin.consLinearEquiv k (fun _ : Fin (n+1) ↦ k)).toLinearMap.comp (LinearMap.inr k k (Vec k n)))
  let T := functionalPolynomial t
  have split (x : Vec k (n+1)) : f x=a*x 0+t (Fin.tail x) := by
    have eq : x=x 0 • Pi.single 0 1+Fin.cons (α:=fun _ : Fin (n+1) ↦ k) 0 (Fin.tail x) := by
      funext i; cases i using Fin.cases <;> simp [Fin.succ_ne_zero,Fin.tail]
    conv_lhs => rw [eq,map_add,map_smul]
    change x 0*a+t (Fin.tail x)=_
    rw [mul_comm]
  have v (x) (hx : x∈zeroLocus k J) : a*x 0+eval (Fin.tail x) T=0 := by
    rw [show eval (Fin.tail x) T=t (Fin.tail x) from eval_functionalPolynomial ..,←split]
    exact kill (Submodule.subset_span hx)
  have radical := (vanishingIdeal_zeroLocus_eq_radical (K:=k) J).trans prime.radical
  have na : a≠0 := by
    intro z
    have tail : T∈I := by
      rw [←ker]
      change Ideal.Quotient.mk J (rename Fin.succ T)=0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [←radical]
      intro x hx
      change eval x (rename Fin.succ T)=0
      rw [eval_rename]
      change eval (Fin.tail x) T=0
      simpa only [z,zero_mul,zero_add] using v x hx
    have killed : Submodule.span k (zeroLocus k I)≤t.ker := Submodule.span_le.mpr
      (fun x hx ↦ (eval_functionalPolynomial t x).symm.trans (hx _ tail))
    apply nf
    apply LinearMap.ext
    intro x
    change f x=0
    have gone : t (Fin.tail x)=0 := killed (span ▸ Submodule.mem_top)
    simpa only [z,zero_mul,zero_add,gone] using split x
  refine ⟨C (-a⁻¹)*T,(functionalPolynomial_hom t).C_mul _,?_⟩
  change Ideal.Quotient.mk J (X 0)=Ideal.Quotient.mk J (rename Fin.succ _)
  apply Ideal.Quotient.eq.mpr
  rw [←radical]
  intro x hx
  change eval x (X 0-rename Fin.succ (C (-a⁻¹)*T))=0
  rw [map_sub,eval_X,eval_rename,map_mul,eval_C,sub_eq_zero]
  change x 0= -a⁻¹*eval (Fin.tail x) T
  have eq := v x hx
  field_simp [na]
  linear_combination eq

end DimensionGrowth
