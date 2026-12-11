/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniPrimeThroughPoints
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial

/-! An integral affine curve in the geometric parameter variety
through two prescribed distinct rational points. -/
public noncomputable section
namespace DimensionGrowth
variable {K : Type} [Field K] [IsAlgClosed K]

omit [IsAlgClosed K] in
private theorem coordinateRing_dimensionNat (R : Type) [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra.FiniteType K R] : ∃ d : ℕ, ringKrullDim R = d := by
  obtain ⟨n,p,onto⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType K R)
  have limit := ringKrullDim_le_of_surjective p.toRingHom onto
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,
    zero_add,Nat.card_fin] at limit
  have nn : 0 ≤ ringKrullDim R := ringKrullDim_nonneg_of_nontrivial
  generalize eq : ringKrullDim R=z at nn limit ⊢
  cases z with
  | bot => simp at nn
  | coe z =>
    induction z using ENat.recTopCoe with
    | top => exact False.elim (ENat.natCast_ne_top n (WithBot.coe_injective (top_le_iff.mp limit)))
    | coe d => exact ⟨d,rfl⟩

omit [IsAlgClosed K] in
private theorem twoPoints_dimensionPos (R : Type) [CommRing R] [IsDomain R] [Algebra K R]
    (x y : R →ₐ[K] K) (diff : x≠y) : 1 ≤ ringKrullDim R := by
  obtain ⟨a,ha⟩ : ∃ a, x a≠y a := by
    by_contra! same
    exact diff (AlgHom.ext same)
  let u := a - algebraMap K R (x a)
  have nz : u≠0 := fun e ↦ ha (by
    have eq : y a-x a=0 := by simpa only [u,map_sub,y.commutes,Algebra.algebraMap_self_apply,map_zero] using congrArg y e
    exact (sub_eq_zero.mp eq).symm)
  have van : x u=0 := by simp [u]
  have onto : Function.Surjective x := fun c ↦ ⟨algebraMap K R c,x.commutes c⟩
  simpa only [ringKrullDim_eq_zero_of_field,zero_add] using
    ringKrullDim_succ_le_of_surjective x.toRingHom onto (mem_nonZeroDivisors_of_ne_zero nz) van

/-- The curve quotient retains the two marked points as algebra maps,
so that their exact lifts can later be used with the normalization. -/
theorem exists_parameterCurveQuotient (R : Type) [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R]
    (x y : R →ₐ[K] K) (diff : x≠y) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra K A) (_ : Algebra.FiniteType K A)
      (π : R →ₐ[K] A), Function.Surjective π ∧ ringKrullDim A=1 ∧
        ∃ a b : A →ₐ[K] K, a.comp π=x ∧ b.comp π=y := by
  classical
  obtain ⟨d,dim⟩ := coordinateRing_dimensionNat (K:=K) R
  induction d using Nat.strong_induction_on generalizing R with
  | ind d ih =>
    have one : 1≤d := by exact_mod_cast (twoPoints_dimensionPos R x y diff).trans_eq dim
    by_cases low : d=1
    · exact ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,AlgHom.id K R,Function.surjective_id,
        by rw [dim,low]; rfl,x,y,rfl,rfl⟩
    let I := RingHom.ker x.toRingHom
    let J := RingHom.ker y.toRingHom
    have maxKer (z : R →ₐ[K] K) : (RingHom.ker z.toRingHom).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective z.toRingHom (fun c ↦ ⟨algebraMap K R c,z.commutes c⟩)
    have large : 2≤ringKrullDim R := by rw [dim]; exact_mod_cast (show 2≤d by omega)
    obtain ⟨P,hP,ne,keep⟩ := Stacks.Bertini.exists_isPrime_ne_bot_le_of_isMaximal_of_isAlgClosed
      (k:=K) large {I,J} (by
        intro m hm
        simp only [Finset.mem_insert,Finset.mem_singleton] at hm
        rcases hm with rfl|rfl
        · exact maxKer x
        · exact maxKer y)
    let π := Ideal.Quotient.mkₐ K P
    let x' := Ideal.Quotient.liftₐ P x (fun a ha ↦ keep I (by simp) ha)
    let y' := Ideal.Quotient.liftₐ P y (fun a ha ↦ keep J (by simp) ha)
    have diff' : x'≠y' := fun e ↦ diff (congrArg (fun t ↦ AlgHom.comp t π) e)
    obtain ⟨a,mema,nza⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    have cut := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
      (mem_nonZeroDivisors_of_ne_zero nza) (Ideal.Quotient.eq_zero_iff_mem.mpr mema)
    obtain ⟨c,dim'⟩ := coordinateRing_dimensionNat (K:=K) (R ⧸ P)
    rw [dim',dim] at cut
    have cd : c+1≤d := by exact_mod_cast cut
    obtain ⟨A,r,dom,alg,ft,φ,onto,dimA,a,b,ea,eb⟩ := ih c (by omega) _ x' y' diff' dim'
    exact ⟨A,r,dom,alg,ft,φ.comp π,onto.comp Ideal.Quotient.mk_surjective,dimA,a,b,
      congrArg (fun t ↦ AlgHom.comp t π) ea,congrArg (fun t ↦ AlgHom.comp t π) eb⟩

end DimensionGrowth
