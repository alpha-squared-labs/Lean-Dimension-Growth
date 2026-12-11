/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.OpenFrameMultiplicity
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldFibreDirections
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! A bounded-degree open in the span of actual differences contains
short integral directions. A fixed good direction gives at most d+1
preimages per direction when counting a fibre in the original box. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix NumberField
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem integralDifference_mem {x y : Vec K n} {R : ℝ} (hR : 0 ≤ R)
    (hx : x ∈ integralBox K n R) (hy : y ∈ integralBox K n R) :
    x-y ∈ integralBox K n (2^finrank ℚ K*R) := by
  have bound (i) : integralWidth (x i-y i) (2^finrank ℚ K*R) := by
    rw [sub_eq_add_neg]
    exact integralWidth_add_same hR ⟨hx.1 i,hx.2 i⟩ ⟨(hy.1 i).neg,fun v ↦ by
      change v.val (-y i)^_ ≤ R
      rw [v.val.map_neg]
      exact hy.2 i v⟩
  exact ⟨fun i ↦ (bound i).1,fun i ↦ (bound i).2⟩

theorem shortSpan_openDirection (K : Type) [Field K] [NumberField K] (n d : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (S : Set (Vec K n)) (R : ℝ), 1 ≤ R → S ⊆ integralBox K n R →
      ∀ P : Poly K n, P.totalDegree ≤ d → (∃ v ∈ Submodule.span K S, eval v P ≠ 0) →
      ∃ v ∈ Submodule.span K S, v ∈ integralBox K n (C*R) ∧ eval v P ≠ 0 := by
  let k := finrank ℚ K
  let A := ((n+1:ℕ):ℝ)^k
  let D := ((d+1:ℕ):ℝ)^k
  have a : 1 ≤ A := one_le_pow₀ (by exact_mod_cast Nat.succ_pos n)
  have e : 1 ≤ D := one_le_pow₀ (by exact_mod_cast Nat.succ_pos d)
  refine ⟨A*D,one_le_mul_of_one_le_of_one_le a e,?_⟩
  rintro S R hR box P deg ⟨v,hv,hit⟩
  obtain ⟨z,mem,span,_⟩ := Submodule.exists_fun_fin_finrank_span_eq K S
  let s := finrank K (Submodule.span K S)
  let M := (Matrix.of z)ᵀ
  have range : LinearMap.range M.mulVecLin = Submodule.span K S := (Matrix.range_mulVecLin _).trans span
  have nz : linearPullback M.mulVecLin P ≠ 0 := by
    obtain ⟨t,ht⟩ := range.symm ▸ hv
    intro no
    exact hit (ht ▸ (eval_linearPullback M.mulVecLin t P).symm.trans (no ▸ map_zero _))
  obtain ⟨g,good⟩ := boundedPolynomialValue (linearPullback M.mulVecLin P) nz ((linearPullback_totalDegree_le _ _).trans deg)
  let t (i : Fin s) := ((g i).val:K)
  have tb : t ∈ integralBox K s D := by
    refine ⟨fun _ ↦ isIntegral_natCast _,fun i w ↦ ?_⟩
    change w ((g i).val:K)^k ≤ ((d+1:ℕ):ℝ)^k
    rw [w.map_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (g i).isLt.le) _
  have cap : s ≤ n+1 := (Submodule.finrank_le (Submodule.span K S)).trans (by rw [finrank_fin_fun]; omega)
  have bpos := zero_le_one.trans hR
  have each (i : Fin n) : integralWidth ((M *ᵥ t) i) ((A*D)*R) := by
    have row : (fun j ↦ z j i) ∈ integralBox K s R := ⟨fun j ↦ (box (mem j)).1 i,fun j ↦ (box (mem j)).2 i⟩
    have width := integralDot_width (zero_le_one.trans e) bpos tb row
    change integralWidth (t ⬝ᵥ fun j ↦ z j i) _ at width
    rw [dotProduct_comm] at width
    exact ⟨width.1,fun w ↦ (width.2 w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg s) (Nat.cast_le.mpr cap) _) (zero_le_one.trans e)) bpos)⟩
  exact ⟨M *ᵥ t,range.le ⟨t,rfl⟩,⟨fun i ↦ (each i).1, fun i ↦ (each i).2⟩,
    fun z ↦ good ((eval_linearPullback M.mulVecLin t P).trans z)⟩

def originalDifferenceSpan {k : Type} [Field k] {n : ℕ} (X : Set (Vec k n)) (p : Vec k n) :=
  Submodule.span k ((fun x : Vec k n ↦ x-p) '' X)

/-- One anchor is used for the whole fibre. Recording the positive
integer translate makes the map from original points injective. -/
theorem shortFibre_openDirections (K : Type) [Field K] [NumberField K] (n d : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (X : Set (Vec K n)) (p : Vec K n) (R : ℝ), p ∈ X → 1 ≤ R → X ⊆ integralBox K n R →
    ∀ P : Poly K n, P.totalDegree ≤ d → (∃ h ∈ originalDifferenceSpan X p, eval h P ≠ 0) →
    ∃ (tag : Vec K n → Fin (d+1)) (f : Vec K n → Vec K n),
      Function.Injective (fun x ↦ (tag x,f x)) ∧ ∀ x ∈ X,
        f x ∈ originalDifferenceSpan X p ∧ f x ∈ integralBox K n (C*R) ∧ eval (f x) P ≠ 0 := by
  obtain ⟨A,hA,selectDir⟩ := shortSpan_openDirection K n d
  let k := finrank ℚ K
  let b := (2:ℝ)^k
  let D := ((d+1:ℕ):ℝ)^k
  have bo : 1 ≤ b := one_le_pow₀ (by norm_num)
  have du : 1 ≤ D := one_le_pow₀ (by exact_mod_cast Nat.succ_pos d)
  let c := (b*D)*(A*b)
  refine ⟨c,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le bo du)
    (one_le_mul_of_one_le_of_one_le hA bo),?_⟩
  intro X p R hp hR box P deg meets
  let S := (fun x : Vec K n ↦ x-p) '' X
  have bp := zero_le_one.trans hR
  have fit : S ⊆ integralBox K n (b*R) := by
    rintro _ ⟨x,hx,rfl⟩
    exact integralDifference_mem bp (box hx) (box hp)
  obtain ⟨w,hw,wb,gw⟩ := selectDir S (b*R) (one_le_mul_of_one_le_of_one_le bo hR) fit P deg meets
  choose tag good using fun x : Vec K n ↦ goodInteger_onLine P deg w (x-p) gw
  let f (x : Vec K n) := w+((tag x).val+1:K) • (x-p)
  have inj : Function.Injective (fun x ↦ (tag x,f x)) := by
    intro x y eq
    have ht : tag x = tag y := congrArg Prod.fst eq
    have h : f x = f y := congrArg Prod.snd eq
    dsimp only [f] at h
    rw [ht] at h
    have nz : ((tag y).val+1:K) ≠ 0 := mod_cast Nat.succ_ne_zero (tag y).val
    exact sub_left_inj.mp (smul_right_injective _ nz (add_left_cancel h))
  refine ⟨tag,f,inj,?_⟩
  intro x hx
  have diff : x-p ∈ S := ⟨x,hx,rfl⟩
  refine ⟨(Submodule.span K S).add_mem hw ((Submodule.span K S).smul_mem _ (Submodule.subset_span diff)),?_,good x⟩
  let j := (tag x).val+1
  have jwidth : integralWidth (j:K) D := ⟨isIntegral_natCast _,fun w ↦ by
    rw [w.map_natCast]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (tag x).isLt : (j:ℝ) ≤ (d+1:ℕ)) _⟩
  have coef : (![1,(j:K)] : Vec K 2) ∈ integralBox K 2 D := by
    constructor <;> intro i <;> fin_cases i
    exacts [isIntegral_one,jwidth.1,fun v ↦ by simpa using du,jwidth.2]
  have db := fit diff
  have enlarge : b*R ≤ A*(b*R) := le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans bo) bp) hA
  have each (i) : integralWidth (f x i) (c*R) := by
    have pair : (![w i,(x-p) i] : Vec K 2) ∈ integralBox K 2 (A*(b*R)) := by
      constructor <;> intro l <;> fin_cases l
      exacts [wb.1 i,db.1 i,wb.2 i,fun v ↦ (db.2 i v).trans enlarge]
    have bound := integralDot_width (zero_le_one.trans du) ((mul_nonneg (zero_le_one.trans bo) bp).trans enlarge) coef pair
    have eq : (![1,(j:K)] : Vec K 2) ⬝ᵥ ![w i,(x-p) i] = f x i := by simp [f,j,dotProduct,Fin.sum_univ_two]
    rw [eq] at bound
    norm_num only [Nat.cast_ofNat] at bound
    rwa [show (2:ℝ)^finrank ℚ K*D*(A*(b*R)) = c*R by dsimp only [c,b,k]; ring] at bound
  exact ⟨fun i ↦ (each i).1,fun i ↦ (each i).2⟩

end DimensionGrowth
