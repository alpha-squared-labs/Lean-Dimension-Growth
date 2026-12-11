/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sixfolds.SixfoldPlaneExtensions
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumOpenWitness
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Many integral witnesses in a prescribed principal open of a short
subspace, over any number field. Every translated line through one open
point has a good integral parameter among 1,...,M+1. -/

public noncomputable section
open Module MvPolynomial NumberField
namespace DimensionGrowth

/-- A good point on the line gives a nonzero value at one of the first
M+1 positive integer translates. -/
theorem goodInteger_onLine {k : Type} [Field k] [CharZero k] {n M : ℕ}
    (G : Poly k n) (deg : G.totalDegree ≤ M) (w x : Vec k n) (good : eval w G ≠ 0) :
    ∃ i : Fin (M+1), eval (w+((i.val+1:k) • x)) G ≠ 0 := by
  let coord (j : Fin n) : Poly k 1 := C (w j) + (X 0+1)*C (x j)
  let P := aeval coord G
  have value (t : k) : eval (fun _ : Fin 1 ↦ t) P = eval (w+(t+1) • x) G := by
    change aeval (R := k) _ (aeval coord G) = _
    rw [comp_aeval_apply]
    simp only [coord,map_add,map_mul,aeval_C,aeval_X,map_one,Algebra.algebraMap_self_apply,
      MvPolynomial.aeval_eq_eval,Pi.add_def,Pi.smul_def,smul_eq_mul]
  have nz : P ≠ 0 := by
    intro eq
    apply good
    simpa only [eq,map_zero,neg_add_cancel,zero_smul,add_zero] using (value (-1)).symm
  have degree : P.totalDegree ≤ M := by
    apply (totalDegree_aeval_le (D := 1) G ?_).trans (by simpa using deg)
    intro j _
    apply (totalDegree_add ..).trans (max_le (by simp) ?_)
    exact (totalDegree_mul ..).trans (by
      simp only [totalDegree_C,add_zero]
      exact (totalDegree_add ..).trans (max_le (TauCeti.totalDegree_X_le _) (by simp)))
  obtain ⟨v,hv⟩ := boundedPolynomialValue P nz degree
  refine ⟨v 0,?_⟩
  rwa [← value ((v 0).val),show (fun _ : Fin 1 ↦ ((v 0).val:k)) = (fun i ↦ ((v i).val:k)) from
    funext fun i ↦ by rw [Subsingleton.elim i 0]]

/-- At every relative width T above the last minimum, a nonempty
principal open of degree ≤ M contains at least T^s/(c J_W) distinct
original integral vectors in a box of width c T. -/
theorem minimumFrame_manyOpenWitnesses (K : Type) [Field K] [NumberField K] (n s M : ℕ) (hs : 0 < s) :
    ∃ c ≥ (1:ℝ), ∀ (W : Submodule K (Vec K n)), finrank K W = s →
      ∀ (G : Poly (Alg K) n) (r : ℕ), G.IsHomogeneous r → 0 < r → r ≤ M →
      (∃ w ∈ W, eval (extendVec (algebraMap K (Alg K)) w) G ≠ 0) →
      ∀ T ≥ (1:ℝ), relMinimum W s ≤ T → ∃ X : Finset (Vec K n),
        T^s ≤ c*planeHeight W*X.card ∧ ∀ x ∈ X, x ∈ W ∧ x ∈ integralBox K n (c*T) ∧
          eval (extendVec (algebraMap K (Alg K)) x) G ≠ 0 := by
  classical
  obtain ⟨a,ha,onePoint⟩ := minimumFrame_openWitness K n s M hs
  obtain ⟨q,hq,bal⟩ := balancedRepresentative K
  obtain ⟨b,hb,translate⟩ := shortFrame_translates K s
  obtain ⟨d,hd,lattice⟩ := latticeMinima K n
  let k := finrank ℚ K
  let D := max (q*a) (2*b)
  let m := (M:ℝ)+1
  have hm : 1 ≤ m := le_add_of_nonneg_left (Nat.cast_nonneg M)
  let c := max ((2:ℝ)^k*m^k*D) (d*m)
  have hc : 1 ≤ c := (one_le_mul_of_one_le_of_one_le hd hm).trans (le_max_right ..)
  refine ⟨c,hc,?_⟩
  intro W rk G r hom hr deg meets T hT last
  let ι := algebraMap K (Alg K)
  let μ (i : Fin s) := relMinimum W (i.val+1)
  have positive (i : Fin s) : 1 ≤ μ i := relMinimum_one_le W (by omega) (by omega)
  have posProd : 0 < ∏ i, μ i := Finset.prod_pos fun i _ ↦ zero_lt_one.trans_le (positive i)
  have product := (lattice W).2.1
  rw [rk] at product
  have μcap (i : Fin s) : μ i ≤ T := (relMinimum_mono W (by omega) rk.ge).trans last
  obtain ⟨z,ind,span,box⟩ := frame_of_minimumWidths W rk (fun i ↦ 2*μ i) (fun _ ↦ le_rfl)
  have two : 1 ≤ 2*T := by linarith
  have zeroBox : (0 : Vec K n) ∈ integralBox K n (2*T) :=
    ⟨fun _ ↦ isIntegral_zero,fun _ v ↦ by simpa [finrank_pos.ne'] using (zero_le_one.trans two)⟩
  obtain ⟨Y,sizeY,fitY⟩ := translate n z _ (2*T) ind two
    (fun i ↦ ⟨by linarith [positive i],mul_le_mul_of_nonneg_left (μcap i) (by norm_num)⟩) box 0 zeroBox
  have enough : T^s ≤ (d*planeHeight W)*Y.card := by
    have simplified : T^s/(∏ i, μ i) ≤ Y.card := by
      simpa only [Finset.prod_mul_distrib,Fin.prod_const,mul_pow,mul_div_mul_left _ _ (by positivity : (2:ℝ)^s ≠ 0)] using sizeY
    exact ((div_le_iff₀ posProd).mp simplified).trans (by
      rw [mul_comm (Y.card:ℝ)]; exact mul_le_mul_of_nonneg_right product (Nat.cast_nonneg _))
  obtain ⟨p,inside,openPt,small⟩ := onePoint W rk G r hom hr deg meets
  obtain ⟨α,nα,balanced⟩ := bal n p
  let w := α • p.rep
  have win : w ∈ W := W.smul_mem α inside
  have good : eval (extendVec ι w) G ≠ 0 := by
    rw [show extendVec ι w = ι α • extendVec ι p.rep from funext fun i ↦ map_mul ι _ _,hom.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero ι).mpr nα)) openPt
  have wBound : q*p.mulHeight ≤ D*T := calc
    _ ≤ q*(a*T) := mul_le_mul_of_nonneg_left (small.trans (mul_le_mul_of_nonneg_left last (zero_le_one.trans ha))) hq.le
    _ ≤ _ := (mul_assoc q a T).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans hT))
  let y (i : Fin (M+1)) (x : Vec K n) := w+(i.val+1:K) • x
  have goodFor (x : Vec K n) : ∃ i, eval (extendVec ι (y i x)) G ≠ 0 := by
    obtain ⟨i,hit⟩ := goodInteger_onLine G (hom.totalDegree_le.trans deg) (extendVec ι w) (extendVec ι x) good
    refine ⟨i,?_⟩
    have eq : extendVec ι (y i x) = extendVec ι w+(i.val+1:Alg K) • extendVec ι x := by
      funext j; simp [extendVec,y,Pi.smul_apply,smul_eq_mul]
    rwa [eq]
  choose t hit using goodFor
  let f (x : Vec K n) := y (t x) x
  let X := Y.image f
  have counted : (Y.card:ℝ) ≤ m*X.card := by
    let tag (x : Vec K n) := (t x,f x)
    have inj : Function.Injective tag := by
      intro x x' eq
      have i := congrArg Prod.fst eq
      have e := congrArg Prod.snd eq
      change t x = t x' at i
      change w+((t x).val+1:K) • x = w+((t x').val+1:K) • x' at e
      rw [i] at e
      have nz : ((t x').val+1:K) ≠ 0 := mod_cast Nat.succ_ne_zero (t x').val
      exact (smul_right_injective _ nz) (add_left_cancel e)
    have card := Finset.card_le_card_of_injOn tag (t := Finset.univ ×ˢ X)
      (fun x hx ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_image_of_mem f hx⟩) inj.injOn
    simpa only [Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,m]
      using (Nat.cast_le (α := ℝ)).mpr card
  refine ⟨X,enough.trans ?_,?_⟩
  · calc
      _ ≤ (d*planeHeight W)*(m*X.card) := mul_le_mul_of_nonneg_left counted
        (mul_nonneg (zero_le_one.trans hd) (Height.mulHeight_pos _).le)
      _ = (d*m)*planeHeight W*X.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
        (Height.mulHeight_pos _).le) (Nat.cast_nonneg _)
  · rintro _ hx
    obtain ⟨x,inY,rfl⟩ := Finset.mem_image.mp (show _ ∈ Y.image f from hx)
    obtain ⟨inSpan,xBox⟩ := fitY x inY
    rw [sub_zero,span] at inSpan
    refine ⟨W.add_mem win (W.smul_mem _ inSpan),?_,hit x⟩
    have xBound : b*(2*T) ≤ D*T := (show b*(2*T) = (2*b)*T by ring).trans_le
      (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hT))
    let j := (t x).val+1
    have jBound : (j:ℝ) ≤ m := by
      dsimp only [m]; exact_mod_cast (show j ≤ M+1 from (t x).isLt)
    have jb : integralWidth (j:K) (m^k) := ⟨isIntegral_natCast _,fun v ↦ by
      rw [v.map_natCast]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) jBound _⟩
    have one : integralWidth (1:K) (m^k) :=
      ⟨isIntegral_one,fun v ↦ by simpa using (one_le_pow₀ (n := k) hm)⟩
    have coeff : (![1,(j:K)] : Vec K 2) ∈ integralBox K 2 (m^k) := by
      constructor <;> intro i <;> fin_cases i
      exacts [one.1,jb.1,one.2,jb.2]
    have each (i : Fin n) : integralWidth ((f x) i) (c*T) := by
      have wx : (![w i,x i] : Vec K 2) ∈ integralBox K 2 (D*T) := by
        constructor <;> intro l <;> fin_cases l
        exacts [balanced.1 i,xBox.1 i,fun v ↦ ((balanced.2 i v).trans wBound),fun v ↦ ((xBox.2 i v).trans xBound)]
      have bound := integralDot_width (zero_le_one.trans (one_le_pow₀ hm))
        ((mul_nonneg hq.le p.mulHeight_pos.le).trans wBound) coeff wx
      have value : (![1,(j:K)] : Vec K 2) ⬝ᵥ ![w i,x i] = f x i := by
        simp [dotProduct,Fin.sum_univ_two,f,y,j,Pi.smul_apply]
      rw [value] at bound
      exact ⟨bound.1,fun v ↦ (bound.2 v).trans ((mul_assoc ((2:ℝ)^k*m^k) D T).symm.trans_le
        (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans hT)))⟩
    exact ⟨fun i ↦ (each i).1,fun i ↦ (each i).2⟩

end DimensionGrowth
