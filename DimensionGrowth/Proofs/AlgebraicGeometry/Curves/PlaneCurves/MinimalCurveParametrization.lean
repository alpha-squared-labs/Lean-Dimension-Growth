/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.MinimalCurveBinaryForms
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalPlaneImage
import DimensionGrowth.Statements.Sources
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! The binary forms recovered from the coordinate pencil parametrize the
given irreducible curve. Its ideal agrees with the ideal of the whole
image because both cones have dimension two. Changing the basis of binary
forms then gives the one-block scroll in the original ambient space. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.MinimalCurve

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {d n : ℕ}

/-- A polynomial parametrization by binary forms recovered on any nonempty
principal open has the full curve as its image closure. -/
theorem binaryImage_ideal (I : Ideal (Poly k n)) [prime : I.IsPrime]
    (dim : ringKrullDim (Poly k n ⧸ I)=2) (positive : 0<d)
    (F : Fin n → Poly k 2) (hom : ∀ i,(F i).IsHomogeneous d) (D : Poly k n) (nd : D∉I)
    (recovery : ∀ x∈zeroLocus k I, ∃ y : Vec k 2, ∀ i, eval y (F i)=eval x D*x i) :
    I=vanishingIdeal k (Set.range (fun y i ↦ eval y (F i))) := by
  classical
  let T := Set.range (fun y i ↦ eval y (F i))
  let J := vanishingIdeal k T
  have incl : J≤I := by
    apply vanishingIdeal_le_prime_of_open I prime D nd
    intro x hx nx
    obtain ⟨y,hy⟩ := recovery x hx
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (eval x D)⁻¹ positive
    refine ⟨a • y,funext fun i ↦ ?_⟩
    change eval (a • y) (F i)=x i
    rw [(hom i).eval_smul,ha,hy,←mul_assoc,inv_mul_cancel₀ nx,one_mul]
  have sub : T⊆parametrizedImage (a:=0) (Set.univ : Set (Vec k 2)) F := by
    rintro _ ⟨y,rfl⟩
    refine ⟨y,Set.mem_univ _,Fin.elim0,?_⟩
    have eq : Fin.append y (Fin.elim0 : Vec k 0)=y := by funext i; fin_cases i <;> rfl
    rw [eq]
  have upper : ringKrullDim (Poly k n ⧸ J)≤2 := by
    have h := (affineDim_mono sub).trans (parametrizedImage_dimension (a:=0) (Set.univ : Set (Vec k 2)) F)
    change affineDim T≤2
    simpa only [affineDim_univ,Nat.cast_zero,add_zero,Nat.cast_ofNat] using h
  change I=J
  apply Eq.symm
  by_contra ne
  obtain ⟨g,hi,hj⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne incl ne)
  let : J.IsPrime := by
    rw [show J=RingHom.ker (aeval (R:=k) F).toRingHom from polynomialOutput_relationIdeal F]
    exact RingHom.ker_isPrime _
  have nz : Ideal.Quotient.mk J g≠0 := fun eq ↦ hj (Ideal.Quotient.eq_zero_iff_mem.mp eq)
  have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor incl)
    (Ideal.Quotient.factor_surjective incl) (mem_nonZeroDivisors_of_ne_zero nz)
    (show Ideal.Quotient.factor incl (Ideal.Quotient.mk J g)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hi)
  rw [dim] at drop
  have impossible := drop.trans upper
  norm_num at impossible

omit [CharZero k] in
/-- Under a basis change in the ambient coordinates the affine cone
parametrized by a basis of binary forms is a rational normal scroll
with one block of degree `d`. -/
theorem binaryBasis_scroll (positive : 0<d) (B : Basis (Fin (d+1)) k (homogeneousSubmodule (Fin 2) k d)) :
    scroll (zeroLocus k (vanishingIdeal k (Set.range (fun y i ↦ eval y (B i).val)))) := by
  classical
  let M := (TauCeti.homogeneousMonomialBasis (σ:=Fin 2) (R:=k) d).reindex (TauCeti.finsuppDegreeFinTwoEquiv d)
  have mono (i : Fin (d+1)) : (M i).val=X 0^i.val*X 1^(d-i.val) := by
    simp [M,X_pow_eq_monomial,monomial_mul_monomial]
  let L := (B.constr (M':=k) k).trans (M.constr (M':=k) k).symm
  let V (y : Vec k 2) : Vec k (d+1) := fun i ↦ eval y (B i).val
  have coords (y : Vec k 2) (i) : L (V y) i=y 0^i.val*y 1^(d-i.val) := by
    let f := (aeval (R:=k) y).toLinearMap.comp (homogeneousSubmodule (Fin 2) k d).subtype
    have ev : B.constr k (V y)=f := B.constr_eq k (fun _ ↦ rfl)
    change (M.constr k).symm (B.constr k (V y)) i=_
    rw [ev,Basis.constr_symm_apply]
    change eval y (M i).val=_
    rw [mono,map_mul,map_pow,map_pow,eval_X,eval_X]
  let E := L.trans (LinearEquiv.funUnique (Fin 1) k (Vec k (d+1))).symm
  refine ⟨1,fun _ ↦ d,E,?_⟩
  congr 2
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨y 1,y 0,fun _ ↦ 1,fun j i ↦ ?_⟩
    change L (V y) i=1*y 1^(d-i.val)*y 0^i.val
    rw [coords,one_mul,mul_comm]
  · rintro ⟨s,t,u,hu⟩
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (u 0) positive
    let y : Vec k 2 := ![t,s]
    refine ⟨a • y,L.injective (funext fun i ↦ ?_)⟩
    change L (V (a • y)) i=L x i
    have eq : L x i=u 0*s^(d-i.val)*t^i.val := hu 0 i
    have scaled : V (a • y)=a^d • V y := funext fun j ↦ (show (B j).val.IsHomogeneous d from (B j).property).eval_smul a y
    rw [scaled,map_smul,Pi.smul_apply,smul_eq_mul,coords,eq,ha]
    change u 0*(t^i.val*s^(d-i.val))=_
    ring

end DimensionGrowth.MinimalCurve
