/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareSpaceSharp
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.Funext

/-! The intrinsic constraints on two binary-square translation spaces.
Interchanging two translations identifies their mixed finite differences. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates
variable {k : Type} [Field k] {n : ℕ} {F : Poly k n}

structure SquareFrame (F : Poly k n) (U : Submodule k (Vec k n)) where
  L : Vec k n →ₗ[k] Vec k 2
  D : U →ₗ[k] Poly k 2
  onto : Function.Surjective L
  ker : U≤L.ker
  inj : Function.Injective D
  quad : ∀ u,(D u).IsHomogeneous 2
  trans : ∀ x (u : U),eval (x+u.val) F=eval x F+eval (L x) (D u)

theorem squareSpace_iff_nonempty (U : Submodule k (Vec k n)) :
    squareSpace F U ↔ Nonempty (SquareFrame F U) :=
  ⟨fun ⟨L,D,s,h,i,q,t⟩ ↦ ⟨⟨L,D,s,h,i,q,t⟩⟩,fun ⟨M⟩ ↦ ⟨M.L,M.D,M.onto,M.ker,M.inj,M.quad,M.trans⟩⟩

namespace SquareFrame
variable {U V : Submodule k (Vec k n)} (M : SquareFrame F U) (N : SquareFrame F V)

theorem quadrics (three : finrank k U=3) : M.D.range=homogeneousSubmodule (Fin 2) k 2 := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨u,rfl⟩
    exact M.quad u
  rw [LinearMap.finrank_range_of_inj M.inj,three,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
    Fintype.card_fin,Nat.multichoose_eq]
  decide

private theorem mixed (u : U) (v : V) (x : Vec k n) :
    eval (M.L x+M.L v.val) (M.D u)-eval (M.L x) (M.D u)=
    eval (N.L x+N.L u.val) (N.D v)-eval (N.L x) (N.D v) := by
  have eq : eval ((x+v.val)+u.val) F=eval ((x+u.val)+v.val) F := by rw [add_right_comm]
  rw [M.trans,N.trans,N.trans,M.trans,map_add,map_add] at eq
  linear_combination eq

/-- If the second translation space moves even one of the first two
normal coordinates, both full binary normal quotients have the same kernel. -/
theorem kernel_eq_of_moves [CharZero k] (three : finrank k U=3) (v : V) (nv : M.L v.val≠0) : M.L.ker=N.L.ker := by
  suffices inc : N.L.ker≤M.L.ker by
    apply (Submodule.eq_of_le_of_finrank_eq inc ?_).symm
    have a := M.L.finrank_range_add_finrank_ker
    have b := N.L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr M.onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at a
    rw [LinearMap.range_eq_top.mpr N.onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at b
    omega
  intro w hw
  have kill : N.L w=0 := hw
  have third (Q : Poly k 2) (hom : Q.IsHomogeneous 2) :
      eval (M.L w+M.L v.val) Q-eval (M.L w) Q=eval (M.L v.val) Q-eval 0 Q := by
    obtain ⟨u,rfl⟩ := (M.quadrics three ▸ hom : Q∈M.D.range)
    have hi := M.mixed N u v w
    have zero := M.mixed N u v 0
    simp only [kill,map_zero,zero_add] at hi zero
    exact hi.trans zero.symm
  obtain ⟨i,nonzero⟩ := Function.ne_iff.mp nv
  change M.L v.val i≠0 at nonzero
  have diag := third (X i^2) (isHomogeneous_X_pow ..)
  simp only [map_pow,eval_X,Pi.add_apply,Pi.zero_apply,zero_pow (by decide : 2≠0),sub_zero] at diag
  have wi : M.L w i=0 := by
    have prod : (M.L w i)*(M.L v.val i)=0 := by linear_combination diag/2
    exact (mul_eq_zero.mp prod).resolve_right nonzero
  change M.L w=0
  funext j
  have off := third (X i*X j) ((isHomogeneous_X k i).mul (isHomogeneous_X k j))
  simp only [map_mul,eval_X,Pi.add_apply,wi,zero_add,zero_mul,Pi.zero_apply,sub_zero] at off
  exact (mul_eq_zero.mp (show M.L v.val i*M.L w j=0 by linear_combination off)).resolve_left nonzero

private theorem nonzeroDegree_at_zero {r d : ℕ} {Q : Poly k r} (hom : Q.IsHomogeneous d) (nd : d≠0) :
    eval 0 Q=0 := by
  rw [eval_zero,constantCoeff_eq]
  exact hom.coeff_eq_zero (by simpa using nd.symm)

/-- A translation by which the cubic changes only by a homogeneous
quadric lies on its singular cone. -/
private theorem singular_shift [Infinite k] {w : Vec k n} {Q : Poly k n} (hom : F.IsHomogeneous 3) (quad : Q.IsHomogeneous 2)
    (shift : ∀ x,eval (x+w) F=eval x F+eval x Q) : w∈singularCone F := by
  have eq : affineTranslate w F=F+Q := MvPolynomial.funext fun x ↦ by rw [affineTranslate_eval,shift,map_add]
  have van := shift 0
  rw [zero_add,nonzeroDegree_at_zero hom (by decide),nonzeroDegree_at_zero quad (by decide),zero_add] at van
  refine ⟨van,fun i ↦ ?_⟩
  have diff := congrArg (fun P : Poly k n ↦ eval 0 (pderiv i P)) eq
  have fz : eval 0 (pderiv i F)=0 := nonzeroDegree_at_zero (d:=2) hom.pderiv (by decide)
  have qz : eval 0 (pderiv i Q)=0 := nonzeroDegree_at_zero (d:=1) quad.pderiv (by decide)
  simpa only [affineTranslate_pderiv,affineTranslate_eval,zero_add,map_add,fz,qz,add_zero] using diff

theorem sum_singular_of_distinct_kernels [CharZero k] (three : finrank k U=3) (neq : M.L.ker≠N.L.ker)
    (hom : F.IsHomogeneous 3) : ((U⊔V : Submodule k (Vec k n)) : Set _)⊆singularCone F := by
  rintro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  let a : U := ⟨u,hu⟩
  let b : V := ⟨v,hv⟩
  have kill : M.L v=0 := by by_contra nz;exact neq (M.kernel_eq_of_moves N three b nz)
  apply singular_shift hom ((homogeneous_linearPullback N.L (N.quad b)).add (homogeneous_linearPullback M.L (M.quad a)))
  intro x
  rw [show x+(u+v)=(x+v)+u by abel,M.trans (x+v) a,N.trans x b,map_add,kill,add_zero,map_add,eval_linearPullback,eval_linearPullback]
  ring

end SquareFrame
end DimensionGrowth.BinaryOutputCoordinates
