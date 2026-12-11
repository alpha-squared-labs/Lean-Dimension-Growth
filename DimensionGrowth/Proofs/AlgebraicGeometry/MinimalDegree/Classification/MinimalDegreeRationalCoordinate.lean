/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeQuadraticExtension
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientInnerProjectionDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.ScalarInvariantTopComponents

/-! Recovering a quadratic integral fraction of weight one on the
minimal-degree variety itself, including points where its displayed
denominator vanishes. The graph uses homogeneous polynomial outputs
and its linear projection is dominant on the original cone. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n m d δ : ℕ}

/-- The vanishing ideal of the polynomial image of any set is the
contraction of the original vanishing ideal under substitution. -/
theorem polynomialImage_vanishingIdeal (S : Set (Vec k n)) (Q : Fin m → Poly k n) :
    vanishingIdeal k ((fun x i ↦ eval x (Q i)) '' S)=(vanishingIdeal k S).comap (aeval (R:=k) Q).toRingHom := by
  ext f
  have eq (x : Vec k n) : eval x (aeval Q f)=eval (fun i ↦ eval x (Q i)) f := by
    change aeval (R:=k) x (aeval Q f)=_
    rw [comp_aeval_apply]; rfl
  constructor
  · intro h x hx
    exact (eq x).trans (h _ ⟨x,hx,rfl⟩)
  · rintro h _ ⟨x,hx,rfl⟩
    exact (eq x).symm.trans (h x hx)

/-- A homogeneous rational coordinate of weight one satisfying a monic
quadratic over the coordinate ring of a variety of minimal degree agrees
with a linear form. The degree of its denominator is arbitrary. -/
theorem minimalDegree_integralQuadraticFraction [IsAlgClosed k] [CharZero k] (I : Ideal (Poly k n))
    (pi : IsProjectiveIdeal I) (span : Submodule.span k (zeroLocus k I)=⊤)
    (degree : DimDegree I d δ) (size : d+δ=n) {r : ℕ} (D N A B : Poly k n)
    (den : D.IsHomogeneous r) (num : N.IsHomogeneous (r+1)) (lin : A.IsHomogeneous 1) (quad : B.IsHomogeneous 2)
    (nd : D∉I) (equation : N^2-D*A*N-D^2*B∈I) : ∃ L : Poly k n,L.IsHomogeneous 1 ∧ N-D*L∈I := by
  classical
  let S := zeroLocus k I
  let V (x : Vec k n) : Vec k (n+1) := Fin.cons (eval x N) (eval x D • x)
  let T := V '' S
  let J := vanishingIdeal k T
  let Q : Fin (n+1) → Poly k n := Fin.cons N (fun i ↦ D*X i)
  have original : vanishingIdeal k S=I := (vanishingIdeal_zeroLocus_eq_radical (K:=k) I).trans pi.2.1.radical
  have val : (fun x i ↦ eval x (Q i))=V := by
    funext x i
    cases i using Fin.cases <;> simp [Q,V,smul_eq_mul]
  have pj : J.IsPrime := by
    rw [show J=vanishingIdeal k (V '' S) from rfl,←val,polynomialImage_vanishingIdeal,original]
    exact pi.2.1.comap _
  have scale (c : k) (x : Vec k n) : V (c • x)=c^(r+1) • V x := by
    funext i
    cases i using Fin.cases with
    | zero => simp [V,num.eval_smul]
    | succ i => simp [V,den.eval_smul,pow_succ,smul_eq_mul]; ring
  have stable (c : k) (z) (hz : z∈T) : c • z∈T := by
    obtain ⟨x,hx,rfl⟩ := hz
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.succ_pos r)
    exact ⟨a • x,homogeneous_zeroLocus_smul I pi.1 hx a,by rw [scale,ha]⟩
  have tail (x : Vec k n) : Fin.tail (V x)=eval x D • x := Fin.tail_cons ..
  have ker : RingHom.ker (projectionTailMap J).toRingHom=I := by
    rw [show J=vanishingIdeal k T from rfl,projectionTailMap_ker]
    apply le_antisymm
    · apply vanishingIdeal_le_prime_of_open I pi.2.1 D nd
      intro x hx nz
      obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (eval x D)⁻¹ (Nat.succ_pos r)
      refine ⟨V (a • x),⟨a • x,homogeneous_zeroLocus_smul I pi.1 hx a,rfl⟩,?_⟩
      rw [tail,den.eval_smul,smul_smul]
      have coeff : (a^r*eval x D)*a=1 := by rw [mul_right_comm,←pow_succ,ha,inv_mul_cancel₀ nz]
      rw [coeff,one_smul]
    · rw [←original]
      apply vanishingIdeal_anti_mono
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rw [tail]
      exact homogeneous_zeroLocus_smul I pi.1 hx _
  have projective : IsProjectiveIdeal J := by
    obtain ⟨i,free⟩ := pi.2.2
    refine ⟨fun f hf t ↦ scalarStable_homogeneousComponent (fun a _ x ↦ stable a x) hf t,pj,i.succ,?_⟩
    intro mem
    apply free
    rw [←ker]
    change Ideal.Quotient.mk J (rename Fin.succ (X i))=0
    simpa using Ideal.Quotient.eq_zero_iff_mem.mpr mem
  have denom : projectionTailMap J D≠0 := fun z ↦ nd (ker ▸ (show D∈RingHom.ker (projectionTailMap J).toRingHom from z))
  have inverse : projectionTailMap J D*Ideal.Quotient.mk J (X 0)=projectionTailMap J N := by
    change Ideal.Quotient.mk J (rename Fin.succ D*X 0)=Ideal.Quotient.mk J (rename Fin.succ N)
    apply Ideal.Quotient.eq.mpr
    rintro _ ⟨x,hx,rfl⟩
    change eval (V x) (rename Fin.succ D*X 0-rename Fin.succ N)=0
    rw [map_sub,map_mul,eval_X,eval_rename,eval_rename]
    change eval (Fin.tail (V x)) D*eval x N-eval (Fin.tail (V x)) N=0
    rw [tail,den.eval_smul,num.eval_smul,pow_succ,sub_self]
  have monic : Ideal.Quotient.mk J (X 0)^2=projectionTailMap J A*Ideal.Quotient.mk J (X 0)+projectionTailMap J B := by
    change Ideal.Quotient.mk J (X 0^2)=Ideal.Quotient.mk J (rename Fin.succ A*X 0+rename Fin.succ B)
    apply Ideal.Quotient.eq.mpr
    rintro _ ⟨x,hx,rfl⟩
    have relation : eval x (N^2-D*A*N-D^2*B)=0 := hx _ equation
    change eval (V x) (X 0^2-(rename Fin.succ A*X 0+rename Fin.succ B))=0
    simp only [map_sub,map_add,map_mul,map_pow,eval_rename,eval_X] at relation ⊢
    change eval x N^2-(eval (Fin.tail (V x)) A*eval x N+eval (Fin.tail (V x)) B)=0
    rw [tail,lin.eval_smul,quad.eval_smul,pow_one]
    linear_combination relation
  obtain ⟨L,linear,recovery⟩ := minimalDegree_quadraticTail_linear J projective I pi ker span degree size D N A B denom inverse monic
  have rel : X 0-rename Fin.succ L∈J := Ideal.Quotient.eq.mp recovery
  refine ⟨L,linear,?_⟩
  rw [←original]
  intro x hx
  have atPoint : eval (V x) (X 0-rename Fin.succ L)=0 := rel _ ⟨x,hx,rfl⟩
  rw [map_sub,eval_X,eval_rename] at atPoint
  change eval x N-eval (Fin.tail (V x)) L=0 at atPoint
  rw [tail,linear.eval_smul,pow_one] at atPoint
  change eval x (N-D*L)=0
  simpa only [map_sub,map_mul] using atPoint

end DimensionGrowth
