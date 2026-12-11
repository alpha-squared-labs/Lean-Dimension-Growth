/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.SmallSectionVertexProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.IndependentInvariantDirections
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.DimensionGrowthOfShortFreeCubics

/-! The four free coefficients of the products with the plane equation
translate independently. If their full inverse image descends, the locus
of constant cosets is the original rational invariant hyperplane. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The common kernel of the four normal coordinates and the free
coefficient of the ternary conic in a geometric five-output model. -/
@[expose] def rationalPlaneConicFiveFree {K : Type} [Field K] {n : ℕ} (F : Poly K n)
    (E : Submodule K (Vec K n)) : Prop :=
  ∃ (A : Mat (Alg K) 3) (G : Poly (Alg K) 4)
    (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4),
    Function.Surjective L ∧ (∀ x,eval x (geometric F)=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G) ∧
    ∀ h,h∈baseSpace E ↔ (L h).1 0=0 ∧ (L h).2=0

/-- The original free space has codimension five and is contained in a
rational invariant hyperplane. The conic and its separate coefficients
may be defined over the algebraic closure. -/
theorem planeConicFive_freeInvariant {K : Type} [Field K] [CharZero K] {n : ℕ} (F : Poly K n)
    (E : Submodule K (Vec K n)) (rational : rationalPlaneConicFiveFree F E) :
    finrank K E+5=n ∧ ∃ H : Submodule K (Vec K n),invariantSection F H E := by
  obtain ⟨A,G,L,sur,form,ker⟩ := rational
  let k := Alg K
  let N := (LinearMap.snd k (Vec k 5) (Vec k 4)).comp L
  let C := (LinearMap.proj 0 : Vec k 5 →ₗ[k] k).comp ((LinearMap.fst k _ _).comp L)
  let P := C.vecCons N
  have onto : Function.Surjective P := by
    intro z
    obtain ⟨x,hx⟩ := sur (Pi.single 0 (z 0),Fin.tail z)
    refine ⟨x,funext fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => change (L x).1 0=z 0;rw [hx];simp
    | succ j => change (L x).2 j=z j.succ;rw [hx];rfl
  have eqker : P.ker=baseSpace E := by
    ext h
    rw [ker]
    constructor
    · intro hh
      exact ⟨congrFun (show P h=0 from hh) 0,funext fun j ↦ congrFun (show P h=0 from hh) j.succ⟩
    · rintro ⟨hc,hn⟩
      change P h=0
      funext i
      cases i using Fin.cases with
      | zero => exact hc
      | succ j => exact congrFun hn j
  have rank := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,eqker,baseSpace_finrank,finrank_fin_fun] at rank
  let a := (LinearMap.proj 0 : Vec k 4 →ₗ[k] k).comp N
  have nonzero : a≠0 := by
    obtain ⟨v,hv⟩ := sur (0,Pi.single 0 1)
    intro zero
    have eq : (L v).2 0=0 := DFunLike.congr_fun zero v
    simp [hv] at eq
  have constant (x : Vec k n) : x∈a.ker ↔ ∀ h∈baseSpace E,eval (x+h) (geometric F)=eval x (geometric F) := by
    constructor
    · intro hx h hh
      obtain ⟨hc,hn⟩ := (ker h).mp hh
      have hx0 : (L x).2 0=0 := hx
      rw [form,form,map_add,Prod.snd_add,hn,add_zero,Prod.fst_add]
      simp [planeConicFiveValues,dot,Fin.sum_univ_succ,hx0,hc]
    · intro fixed
      obtain ⟨h,hh⟩ := sur (Pi.single (1:Fin 5) 1,0)
      have inside : h∈baseSpace E := (ker h).mpr (by simp [hh])
      have eq := fixed h inside
      rw [form,form,map_add,hh,Prod.snd_add,add_zero,Prod.fst_add] at eq
      change (L x).2 0=0
      have prod : (L x).2 0 * (L x).2 0=0 := by
        simpa [dot,planeConicFiveValues,Fin.sum_univ_succ,Pi.single_apply,add_mul,add_assoc] using eq
      exact (mul_eq_zero.mp prod).elim id id
  have transport (σ : k ≃ₐ[K] k) (x : Vec k n) :
      eval (extendVec σ.toRingHom x) (geometric F)=σ (eval x (geometric F)) := by
    have fixed : σ.toRingHom.comp (algebraMap K k)=algebraMap K k := RingHom.ext σ.commutes
    have eq := MvPolynomial.map_eval σ.toRingHom x (geometric F)
    rw [geometric,MvPolynomial.map_map,fixed] at eq
    exact eq.symm
  have stable (σ : k ≃ₐ[K] k) : geometricPlaneAction n σ a.ker=a.ker := by
    apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ _)
    rintro _ ⟨x,hx,rfl⟩
    apply (constant _).mpr
    intro v hv
    have mem : v∈geometricPlaneAction n σ (baseSpace E) := by rwa [geometricPlaneAction_baseSpace]
    obtain ⟨w,hw,rfl⟩ := mem
    change eval (extendVec σ.toRingHom x+extendVec σ.toRingHom w) (geometric F)=eval (extendVec σ.toRingHom x) (geometric F)
    rw [←show extendVec σ.toRingHom (x+w)=extendVec σ.toRingHom x+extendVec σ.toRingHom w from
      funext fun i ↦ σ.map_add (x i) (w i),transport,transport,(constant x).mp hx w hw]
  let H := planeFieldPoints K a.ker
  have desc : baseSpace H=a.ker := baseSpace_of_galoisStable a.ker (fun σ ↦ congrArg SetLike.coe (stable σ))
  have dim : finrank K H+1=n := by
    rw [←baseSpace_finrank H,desc]
    exact (Module.Dual.finrank_ker_add_one_of_ne_zero nonzero).trans (finrank_fin_fun k)
  have geom (x : Vec K n) (hx : x∈E) : extendVec (algebraMap K k) x∈baseSpace E := Submodule.subset_span ⟨x,hx,rfl⟩
  refine ⟨by omega,H,dim,fun x hx ↦ congrFun ((ker _).mp (geom _ hx)).2 0,?_⟩
  intro x hx h hh
  let φ := algebraMap K k
  apply φ.injective
  rw [MvPolynomial.map_eval,MvPolynomial.map_eval]
  change eval (extendVec φ (x+h)) (geometric F)=eval (extendVec φ x) (geometric F)
  rw [show extendVec φ (x+h)=extendVec φ x+extendVec φ h from funext fun i ↦ φ.map_add (x i) (h i)]
  exact (constant _).mp hx _ (geom _ hh)

/-- At any coefficient height a descended free space within the stated
Plücker-height budget gives dimension growth in the short-free box. -/
theorem planeConicFive_free_shortFree (K : Type) [Field K] [NumberField K]
    (n : ℕ) (lo : 9≤n) (D : ℝ) (one : 1≤D) : ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦
      (∃ E : Submodule K (Vec K n),rationalPlaneConicFiveFree F E ∧
        planeHeight E≤D*B^(((n-5:ℕ):ℝ)/3)) ∧ shortFree F (M*B)) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨M,unit,count⟩ := smallInvariantSection_projective invariantVertexSmallHeight_proved K n D one
  refine ⟨M,unit,((strongCoefficientCutoff_proved K n).union ((nonnormalOrPlaneCubicBase_proved K n).union count)).monoFamily ?_⟩
  rintro F B geo ⟨⟨E,rational,height⟩,free⟩
  by_cases high : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,high⟩
  by_cases singular : singularCodim F 1
  · exact Or.inr (Or.inl ⟨by omega,Or.inl singular⟩)
  obtain ⟨dim,H,inv⟩ := planeConicFive_freeInvariant F E rational
  have d : finrank K E=n-5 := by omega
  exact Or.inr (Or.inr ⟨singular,le_of_not_ge high,free,H,E,inv,by omega,by simpa [d] using height⟩)

/-- In eight projective dimensions this height condition on the free
space alone gives the estimate, at every coefficient height and with
arbitrary vertex-line height. -/
theorem planeConicFive_ten_freeHeight (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] (D : ℝ) (one : 1≤D) :
    withEpsilon K 10 (fun F B ↦ ∃ E : Submodule K (Vec K 10),rationalPlaneConicFiveFree F E ∧
      planeHeight E≤D*B^(5/3:ℝ)) := by
  obtain ⟨M,unit,count⟩ := planeConicFive_free_shortFree K 10 (by decide) D one
  have base : withEpsilon K 9 (fun _ _ ↦ True) := fun ε pos ↦ cubicEstimate_of_variety (d:=7) (seven K 8 ε pos)
  have short := cubicCount_of_shortVertexLine 9 (by decide) base M (zero_lt_one.trans_le unit)
  apply (short.union count).monoFamily
  rintro F B geo ⟨E,rational,height⟩
  by_cases free : shortFree F (M*B)
  · exact Or.inr ⟨⟨E,rational,by simpa using height⟩,free⟩
  · exact Or.inl free

end DimensionGrowth
