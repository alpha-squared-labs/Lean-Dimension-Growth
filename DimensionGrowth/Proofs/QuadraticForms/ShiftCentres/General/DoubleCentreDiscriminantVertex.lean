/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.DoubleCentreVertexLift
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-! A discriminant vertex transverse to the leading hyperplane would
make one original singular-centre coordinate linear on a spanning
component. Consequently every discriminant vertex lifts to the cubic. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

/-- A vertex of the quartic discriminant lies in the leading hyperplane
as soon as the double-centre cubic has a spanning integral singular set. -/
theorem doubleCentreCubic_vertexInHyperplane {L A B C₀ : Poly k n}
    {S : Set (Vec k ((n+1)+1))} (prime : (vanishingIdeal k S).IsPrime) (spans : Submodule.span k S=⊤)
    (sing : S⊆singularCone (innerProjectionForm (innerProjectionForm L A) (innerProjectionForm B C₀)))
    (lin : L.IsHomogeneous 1) (nl : L≠0) (qa : A.IsHomogeneous 2) (qb : B.IsHomogeneous 2)
    (w : Vec k n) (vertexD : w∈vertex (L*C₀-B*A)) : eval w L=0 := by
  let D := L*C₀-B*A
  obtain ⟨c,eqL⟩ := homogeneous_one lin
  let l : Vec k n →ₗ[k] k := Fintype.linearCombination k c
  have val (y : Vec k n) : eval y L=l y := by simp [eqL,linForm,l,Fintype.linearCombination_apply,mul_comm]
  rw [val]
  by_contra nw
  let T : Vec k n →ₗ[k] Vec k n := LinearMap.id + ((-(l w)⁻¹) • l).smulRight w
  have rep (y : Vec k n) : T y=y+(-(l w)⁻¹*l y) • w := rfl
  have cut (y : Vec k n) : eval (T y) L=0 := by
    rw [val,rep,map_add,map_smul,smul_eq_mul]
    field_simp
    ring
  let π : Vec k ((n+1)+1) →ₗ[k] Vec k n := LinearMap.pi fun i ↦ LinearMap.proj i.succ.succ
  let u : Vec k ((n+1)+1) →ₗ[k] k := LinearMap.proj 0
  let v : Vec k ((n+1)+1) →ₗ[k] k := LinearMap.proj (0 : Fin (n+1)).succ
  have onto : Function.Surjective π := fun y ↦ ⟨Fin.cons 0 (Fin.cons 0 y),by ext i; simp [π]⟩
  have rows (x) (hx : x∈S) :
      v x*eval (π x) L+eval (π x) A=0 ∧ u x*eval (π x) L+eval (π x) B=0 ∧
      v x*eval (π x) B+eval (π x) C₀=0 := by
    have point : Fin.cons (u x) (Fin.cons (v x) (π x))=x := by
      change Fin.cons (x 0) (Fin.cons (Fin.tail x 0) (Fin.tail (Fin.tail x)))=x
      simp only [Fin.cons_self_tail]
    obtain ⟨q,g,gr⟩ := (innerProjectionForm_singular _ _ (u x) (Fin.cons (v x) (π x))).mp (point.symm ▸ sing hx)
    have head := gr 0
    simp only [innerProjectionForm_gradient,Fin.cons_zero] at head
    exact ⟨(innerProjectionForm_eval ..).symm.trans q,head,(innerProjectionForm_eval ..).symm.trans g⟩
  let τ := T.comp π
  have factors : linearPullback τ B*linearPullback τ A∈vanishingIdeal k S := by
    intro x hx
    obtain ⟨ra,_,rc⟩ := rows x hx
    have d0 : eval (π x) D=0 := by
      simp only [D,map_sub,map_mul]
      linear_combination eval (π x) L*rc-eval (π x) B*ra
    have tr : eval (T (π x)) D=0 := (eval_add_vertex D vertexD (π x) _).trans d0
    simp only [D,map_sub,map_mul,cut,zero_mul,zero_sub,neg_eq_zero] at tr
    change eval x (linearPullback τ B*linearPullback τ A)=0
    simpa only [map_mul,eval_linearPullback,τ,LinearMap.comp_apply] using tr
  let I : Ideal (Poly k n) := Ideal.span {L}
  have il := irreducible_of_totalDegree_eq_one (lin.totalDegree nl) (by
    intro t h; apply isUnit_iff_ne_zero.mpr; rintro rfl
    exact nl (MvPolynomial.ext L 0 fun d ↦ by simpa using h d))
  let _ : I.IsPrime := (Ideal.span_singleton_prime nl).mpr il.prime
  have div (Q : Poly k n) : L∣Q-linearPullback T Q := by
    apply Ideal.mem_span_singleton.mp
    change Q-linearPullback T Q∈I
    rw [←IsPrime.vanishingIdeal_zeroLocus (K:=k) I]
    intro y hy
    have ly : l y=0 := (val y).symm.trans (hy L (Ideal.mem_span_singleton_self L))
    change eval y (Q-linearPullback T Q)=0
    simp only [map_sub,eval_linearPullback,rep,ly,mul_zero,zero_smul,add_zero,sub_self]
  have impossible (Q : Poly k n) (quad : Q.IsHomogeneous 2) (z : Vec k ((n+1)+1) →ₗ[k] k)
      (axis : ∃ x, π x=0 ∧ z x≠0) (rel : ∀ x∈S,z x*eval (π x) L+eval (π x) Q=0)
      (van : linearPullback τ Q∈vanishingIdeal k S) : False := by
    apply spanningCoordinate_not_divide prime spans π onto z axis lin nl
      (quad.sub (homogeneous_linearPullback T quad)) _ (div Q)
    intro x hx
    have zero := van x hx
    change eval x (linearPullback τ Q)=0 at zero
    rw [eval_linearPullback] at zero
    change eval (T (π x)) Q=0 at zero
    rw [map_sub,eval_linearPullback,zero,sub_zero]
    exact rel x hx
  rcases prime.mem_or_mem factors with b | a
  · exact impossible B qb u ⟨Pi.single 0 1,by ext i; simp [π,Fin.succ_ne_zero],by simp [u]⟩
      (fun x hx ↦ (rows x hx).2.1) b
  · exact impossible A qa v ⟨Fin.cons 0 (Fin.cons 1 (0 : Vec k n)),by ext i; simp [π],by simp [v]⟩
      (fun x hx ↦ (rows x hx).1) a

/-- The two original projection axes cost at most two effective
variables beyond those of the discriminant. -/
theorem doubleCentreCubic_effective_le {L A B C₀ : Poly k n}
    {S : Set (Vec k ((n+1)+1))} (prime : (vanishingIdeal k S).IsPrime) (spans : Submodule.span k S=⊤)
    (sing : S⊆singularCone (innerProjectionForm (innerProjectionForm L A) (innerProjectionForm B C₀)))
    (lin : L.IsHomogeneous 1) (nl : L≠0) (qa : A.IsHomogeneous 2) (qb : B.IsHomogeneous 2) :
    effective (innerProjectionForm (innerProjectionForm L A) (innerProjectionForm B C₀))≤effective (L*C₀-B*A)+2 := by
  let D := L*C₀-B*A
  let H := innerProjectionForm (innerProjectionForm L A) (innerProjectionForm B C₀)
  let V := (Fintype.linearCombination k (fun i ↦ pderiv i D)).ker
  let U := (Fintype.linearCombination k (fun i ↦ pderiv i H)).ker
  let π : Vec k ((n+1)+1) →ₗ[k] Vec k n := LinearMap.pi fun i ↦ LinearMap.proj i.succ.succ
  have nf := doubleCentreCubic_discriminant_not_dvd prime spans sing lin nl qa qb
  have incl : V≤U.map π := by
    intro w hw
    have van := doubleCentreCubic_vertexInHyperplane prime spans sing lin nl qa qb w hw
    have dL : polar L w=0 := by rw [polar_homogeneous_one lin,van,map_zero]
    obtain ⟨a,b,h⟩ := innerPencil_cubicVertexLift lin nl qa qb nf w dL hw
    exact ⟨Fin.cons a (Fin.cons b w),h,by ext i; simp [π]⟩
  have bound : finrank k V≤finrank k U := (Submodule.finrank_mono incl).trans (Submodule.finrank_map_le π U)
  have dRank : effective D+finrank k V=n := (vertex_kernel_rank D).2
  have hRank : effective H+finrank k U=(n+1)+1 := (vertex_kernel_rank H).2
  change effective H≤effective D+2
  omega

end DimensionGrowth
