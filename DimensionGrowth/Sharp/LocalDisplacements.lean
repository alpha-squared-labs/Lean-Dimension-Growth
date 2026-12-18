/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import TauCeti.Algebra.MvPolynomial.Degrees
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyDisplacements
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.OpenFrameMultiplicity
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldFibreDirections
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences
public import DimensionGrowth.Sharp.FibreLayers
import Mathlib.Tactic

/-! Exact endpoint. Adapted from ShortFibreDifferences. -/
@[expose] public noncomputable section
open Module NumberField Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpHeavy

theorem localDirections (K : Type) [Field K] [NumberField K] (n d : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (X : Set (Vec K n)) (p : Vec K n) (R : ℝ), p ∈ X → 1 ≤ R → (∀ x ∈ X, x-p ∈ integralBox K n (2^finrank ℚ K*R)) →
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
  intro X p R _hp hR box P deg meets
  let S := (fun x : Vec K n ↦ x-p) '' X
  have bp := zero_le_one.trans hR
  have fit : S ⊆ integralBox K n (b*R) := by
    rintro _ ⟨x,hx,rfl⟩
    exact box x hx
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


variable {k : Type} [Field k] {n : ℕ}

private def displacementDet (M : Vec k n →ₗ[k] Mat k 3) : Poly k n :=
  (Matrix.of fun i j ↦ functionalPolynomial ((LinearMap.proj j).comp ((LinearMap.proj i).comp M))).det

private theorem displacementDet_value (M : Vec k n →ₗ[k] Mat k 3) (x : Vec k n) :
    eval x (displacementDet M) = (M x).det := by
  rw [displacementDet,RingHom.map_det]
  congr 1
  ext i j
  exact eval_functionalPolynomial _ x

private theorem displacementDet_degree (M : Vec k n →ₗ[k] Mat k 3) : (displacementDet M).totalDegree ≤ 3 :=
  (totalDegree_det_le (M := Matrix.of fun i j ↦ functionalPolynomial ((LinearMap.proj j).comp ((LinearMap.proj i).comp M)))
    (d := 1) (fun _ _ ↦ (functionalPolynomial_hom _).totalDegree_le)).trans (by decide)

/-- In one light fibre every original point is encoded by a short original
displacement and one of four tags. Its polar is a smooth conic through
that same light value. -/
theorem fourLocal (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1:ℝ), ∀ (G : Poly K 7) (w : Vec ℝ 7) (L : Vec K 9 →ₗ[K] Vec K 7)
      (σ : Equiv.Perm (Fin 7)) (X : Set (Vec K 9)) (p : Vec K 9) (R : ℝ),
      G.IsHomogeneous 3 → normalWeights G w → (∀ i : Fin 4, 1/2 < w (σ (Fin.natAdd 3 i))) →
      1 ≤ R → narrow (fourHeavyBaseMap L σ) X R → p ∈ X →
      sortedFibreIsKernel (m := 3) (h := 4) G (L '' X) (L p) σ →
      fourHeavyRegularDifference G (L '' X) (L p) σ →
      let Z := fourHeavyBaseMap L σ
      let Q := (fourHeavyQuadrics G σ).comp (fourHeavyTopMap L σ)
      ∃ (tag : Vec K 9 → Fin 4) (f : Vec K 9 → Vec K 9), Function.Injective (fun x ↦ (tag x,f x)) ∧
        ∀ x ∈ X, Z x = Z p → Z (f x) = 0 ∧ f x ∈ integralBox K 9 (C*R) ∧
          geoForm 2 (Q (f x)) ∧ eval (Z p) (Q (f x)) = 0 := by
  obtain ⟨C,hC,chooseDir⟩ := localDirections K 9 3
  refine ⟨C,hC,?_⟩
  intro G w L σ X p R hom weights heavy hR box inside full reg Z Q
  let T := fourHeavyTopMap L σ
  let M := (quadricHessian K 3).comp Q
  let Y := {x ∈ X | Z x = Z p}
  let W := originalDifferenceSpan Y p
  have img := fourHeavy_differenceImage L σ X p
  change W.map T = _ at img
  have good : ∃ h ∈ W, eval h (displacementDet M) ≠ 0 := by
    obtain ⟨v,hv,nd⟩ := reg
    obtain ⟨h,hh,eq⟩ := img.ge hv
    refine ⟨h,hh,?_⟩
    rw [displacementDet_value]
    change (quadricHessian K 3 (fourHeavyQuadrics G σ (T h))).det ≠ 0
    rwa [eq]
  have kernel : W ≤ LinearMap.ker Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,⟨_,same⟩,rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [map_sub,same,sub_self])
  obtain ⟨tag,f,inj,fit⟩ := chooseDir Y p R ⟨inside,rfl⟩ hR (fun x hx ↦ box x hx.1 p inside hx.2) _ (displacementDet_degree M) good
  refine ⟨tag,f,inj,?_⟩
  intro x hx eq
  obtain ⟨inW,small,nd⟩ := fit x ⟨hx,eq⟩
  have top := img.le (Submodule.mem_map_of_mem inW)
  have ev := full.le top
  refine ⟨kernel inW,small,ternaryHessian_geoForm (fourHeavyQuadrics_homogeneous hom σ (T (f x)))
    (fun z ↦ nd ((displacementDet_value M (f x)).trans z)),?_⟩
  exact (fourHeavyQuadrics_value hom weights σ heavy (T (f x)) (L p)).trans ev


theorem threeLocal {K : Type} [Field K] [NumberField K] (G : Poly K 7)
    (L : Vec K n →ₗ[K] Vec K 7) (σ : Equiv.Perm (Fin 7)) (X : Set (Vec K n)) (p : Vec K n)
    (R : ℝ) (box : narrow (threeHeavyBaseMap L σ) X R) (hp : p ∈ X)
    (big : 1 ≤ finrank K (fibreDifferenceSpan (L '' X) (L p) (fun i : Fin 4 ↦ σ (i.castAdd 3))
      (fun i : Fin 3 ↦ σ (Fin.natAdd 4 i))))
    (full : sortedFibreIsKernel (m := 4) (h := 3) G (L '' X) (L p) σ) :
    let Z := threeHeavyBaseMap L σ
    let T := threeHeavyTopMap L σ
    ∃ (tag : Vec K n → Fin 2) (f : Vec K n → Vec K n), Function.Injective (fun x ↦ (tag x,f x)) ∧
      ∀ x ∈ X, Z x = Z p → Z (f x) = 0 ∧ f x ∈ integralBox K n (2^finrank ℚ K*R) ∧ T (f x) ≠ 0 ∧
        eval (L p) (fibrePolarMap G (fun i : Fin 3 ↦ σ (Fin.natAdd 4 i)) (T (f x))) = 0 := by
  classical
  intro Z T
  let base (i : Fin 4) := σ (i.castAdd 3)
  let top (i : Fin 3) := σ (Fin.natAdd 4 i)
  let W := fibreDifferenceSpan (L '' X) (L p) base top
  have diff (x : Vec K n) : T (x-p) = (L x-L p) ∘ top := funext fun i ↦ congrFun (L.map_sub x p) (top i)
  obtain ⟨p',hp',same,distinct⟩ : ∃ p' ∈ X, Z p' = Z p ∧ T p' ≠ T p := by
    by_contra! only
    have zero : W = ⊥ := by
      apply le_antisymm _ bot_le
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨⟨x,hx,rfl⟩,same⟩,rfl⟩
      change (L x-L p) ∘ top = 0
      rw [← diff,map_sub,only x hx same,sub_self]
    change 1 ≤ finrank K W at big
    rw [zero,finrank_bot] at big
    omega
  let tag (x : Vec K n) : Fin 2 := if T x = T p then 1 else 0
  let anchor : Fin 2 → Vec K n := ![p,p']
  let f (x : Vec K n) := x-anchor (tag x)
  have inj : Function.Injective (fun x ↦ (tag x,f x)) := by
    intro x y h
    have a : tag x = tag y := congrArg Prod.fst h
    have b : f x = f y := congrArg Prod.snd h
    simpa only [f,a,sub_left_inj] using b
  refine ⟨tag,f,inj,?_⟩
  intro x hx eq
  have anc : anchor (tag x) ∈ X ∧ Z (anchor (tag x)) = Z p ∧ T (anchor (tag x)) ≠ T x := by
    by_cases t : T x = T p
    · simpa [tag,t,anchor] using And.intro hp' (And.intro same distinct)
    · simpa [tag,t,anchor] using And.intro hp (Ne.symm t)
  have mem (y) (hy : y ∈ X) (eqy : Z y = Z p) : T (y-p) ∈ W := by
    rw [diff]; exact Submodule.subset_span ⟨L y,⟨⟨y,hy,rfl⟩,eqy⟩,rfl⟩
  have value : T (f x) ∈ W := by
    have sub := W.sub_mem (mem x hx eq) (mem _ anc.1 anc.2.1)
    simpa only [f,map_sub,sub_sub_sub_cancel_right] using sub
  exact ⟨by simp only [f,map_sub,eq,anc.2.1,sub_self],box x hx _ anc.1 (eq.trans anc.2.1.symm),
    fun h ↦ anc.2.2 ((sub_eq_zero.mp ((T.map_sub ..).symm.trans h)).symm),full.le value⟩

end DimensionGrowth.SharpHeavy
