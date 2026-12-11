/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HypersurfaceResidueCovers
public import DimensionGrowth.Proofs.Arithmetic.Interpolation.HypersurfaceInterpolationPrimes
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic

/-! Degree-uniform covering for projective hypersurfaces in all
positive dimensions, obtained on the original relative height ball
by combining high and low reduction multiplicities. -/

public noncomputable section
open MvPolynomial NumberField Module
open scoped Classical
namespace DimensionGrowth

/-- Combine the local multiplicity tests over a chosen prime window. The
degree of the global high-multiplicity interpolation and the prime norms
can be selected independently of the height, subject to the two budgets. -/
theorem hypersurface_residueCoverAtScale {K : Type} [Field K] [NumberField K]
    {n δ m t : ℕ} {A B L Q : ℝ} {F : Poly K (n+2)} (model : HypersurfaceIntegralFrame F δ A)
    (hom : F.IsHomogeneous δ) (dim : 0<n) (degree : 4*(n+1)≤δ)
    (aOne : 1≤A) (bTwo : 2≤B) (lOne : 1≤L) (qp : 0≤Q) (hm : 0<m) (proper : t<δ)
    (highFit : (n+2)*δ<m*(t+1)) (small : ∀ μ : ℕ, μ<m → ((n:ℝ)+1)*μ*L^n≤δ)
    (S : Finset (Ideal (𝓞 K))) (num : (S.card:ℝ)≤Q)
    (primes : ∀ P∈S, P∈primeDyad K Q ∧ A<P.absNorm ∧
      4*(((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+Real.log B)<L*Real.log P.absNorm)
    (budget : let s := (t+(n+1)).choose (n+1)
      (s.factorial:ℝ)^finrank ℚ K*(A*B)^(t*s)<∏ P∈S, (P.absNorm:ℝ)) :
    ∃ cuts : Finset (Poly K (n+2)), (cuts.card:ℝ)≤1+Q*(2*Q)^(n+2) ∧
      (∀ G∈cuts, G≠0 ∧ G.IsHomogeneous (δ-1)) ∧
      ∀ p∈atHeight (hypersurface F) B, ∃ G∈cuts, p∈hypersurface G := by
  have maximal (P) (hP : P∈S) := (primes P hP).1.2.1.isMaximal (primes P hP).1.1
  let H := {p : Point K (n+2) | p∈atHeight (hypersurface F) B ∧
    ∀ P (hP : P∈S), residueOrderAtLeast P (maximal P hP) model.equation (model.x p) m}
  have finite : H.Finite := (atHeight_finite (hypersurface F) B).subset (fun p hp ↦ hp.1)
  let _ : Finite H := finite.to_subtype
  have width (p : H) (j) : integralWidth (model.x p.val j:K) (A*B) :=
    ⟨(model.width p.val j).1,fun v ↦ ((model.width p.val j).2 v).trans
      (mul_le_mul_of_nonneg_left p.property.1.2 (zero_le_one.trans aOne))⟩
  obtain ⟨G,ng,hG,high⟩ := highMultiplicity_globalInterpolation model.equation model.homogeneous hm highFit
    (fun p : H ↦ model.x p.val) (A*B) (mul_nonneg (zero_le_one.trans aOne) (by linarith)) width S maximal
    (fun P hP ↦ (primes P hP).1.1) (fun P hP ↦ model.equationReduction P (primes P hP).2.1)
    (fun P hP p ↦ p.property.2 P hP) budget
  let G' := G*X 0^(δ-1-t)
  have nG' : G'≠0 := mul_ne_zero ng (pow_ne_zero _ (X_ne_zero _))
  have hG' : G'.IsHomogeneous (δ-1) := by
    convert hG.mul ((isHomogeneous_X K (0:Fin (n+2))).pow (δ-1-t)) using 1
    omega
  have localCuts (P : S) := hypersurface_lowMultiplicityPrimeCoverAtScale model hom dim degree aOne bTwo P.val
    (primes _ P.property).1.1 (maximal _ P.property) (primes _ P.property).2.1 lOne (primes _ P.property).2.2 small
  choose cuts card forms cover using localCuts
  let union := Finset.univ.biUnion cuts
  have per (P : S) : ((cuts P).card:ℝ)≤(2*Q)^(n+2) := (by exact_mod_cast card P :
    ((cuts P).card:ℝ)≤(P.val.absNorm:ℝ)^(n+2)).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (primes _ P.property).1.2.2.2 _)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun P _ ↦ per P)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at sum
  have bound : (union.card:ℝ)≤Q*(2*Q)^(n+2) := (by exact_mod_cast (Finset.card_biUnion_le (s:=Finset.univ) (t:=cuts)) :
    (union.card:ℝ)≤∑ P : S, ((cuts P).card:ℝ)).trans
      (sum.trans (mul_le_mul_of_nonneg_right num (pow_nonneg (by positivity : 0≤2*Q) _)))
  refine ⟨insert G' union,?_,?_,?_⟩
  · have insertCost : ((insert G' union).card:ℝ)≤(union.card:ℝ)+1 := by exact_mod_cast Finset.card_insert_le G' union
    exact insertCost.trans (by linarith only [bound])
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | mem
    · exact ⟨nG',hG'⟩
    obtain ⟨P,_,inside⟩ := Finset.mem_biUnion.mp mem
    exact forms P g inside
  · intro p hp
    by_cases all : p∈H
    · obtain ⟨a,na,lift⟩ := model.lifts p
      have val := high ⟨p,all⟩
      change eval ((algebraMap (𝓞 K) K) ∘ model.x p) G=0 at val
      rw [lift,hG.eval_smul] at val
      have on := (mul_eq_zero.mp val).resolve_left (pow_ne_zero _ na)
      exact ⟨G',Finset.mem_insert_self ..,show eval p.rep (G*_) = 0 by rw [map_mul,on,zero_mul]⟩
    · obtain ⟨P,hP,low⟩ : ∃ P, ∃ hP : P∈S, ¬residueOrderAtLeast P (maximal P hP) model.equation (model.x p) m := by
        by_contra! high
        exact all ⟨hp,high⟩
      let i : S := ⟨P,hP⟩
      obtain ⟨g,hg,on⟩ := cover i p hp low
      exact ⟨g,Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩),on⟩

/-- Once δ > 4(n+1)(n+2)(1+log B)^n, all height-B points of a
projective hypersurface of dimension n are covered by polylogarithmically
many nonzero forms of degree δ−1. Neither irreducibility of the
equation nor good reduction of its special fibres is assumed. -/
theorem largeDegreeHypersurface_cover (K : Type) [Field K] [NumberField K] (n : ℕ) (dim : 0<n) :
    let D := 4*((n:ℝ)+1)*(n+2); let e := n*(n+2)+1; let κ := e*(n+3)
    ∃ C≥(1:ℝ), ∀ {δ : ℕ} (F : Poly K (n+2)) (B : ℝ), F.IsHomogeneous δ → F≠0 → 2≤B →
      let L := 1+Real.log B; D*L^n<δ → ∃ cuts : Finset (Poly K (n+2)), (cuts.card:ℝ)≤C*L^κ ∧
      (∀ G∈cuts, G≠0 ∧ G.IsHomogeneous (δ-1)) ∧ ∀ p∈atHeight (hypersurface F) B, ∃ G∈cuts, p∈hypersurface G := by
  intro D e κ
  obtain ⟨A,aOne,models⟩ := hypersurfaceIntegralFrames K (n+2)
  have nn : (0:ℝ)≤n := Nat.cast_nonneg _
  have den : (0:ℝ)<(n:ℝ)+1 := by positivity
  have dFour : 4*((n:ℝ)+1)≤D :=
    le_mul_of_one_le_right (by positivity) (by linarith : 1≤(n:ℝ)+2)
  have dOne : 1≤D := (show 1≤4*((n:ℝ)+1) by linarith).trans dFour
  obtain ⟨M,mOne,select⟩ := hypersurfaceInterpolation_primes K n aOne dOne
  let C := 1+2^(n+2)*M^(n+3)
  refine ⟨C,le_add_of_nonneg_right (by positivity [zero_le_one.trans mOne]),?_⟩
  intro δ F B hom nf bTwo L large
  obtain ⟨model⟩ := models F hom nf
  have lOne : 1≤L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have lPow : 1≤L^n := one_le_pow₀ lOne
  have dL := le_mul_of_one_le_right (zero_le_one.trans dOne) lPow
  have degree : 4*(n+1)≤δ := by exact_mod_cast (dFour.trans (dL.trans large.le))
  have dp : (0:ℝ)<δ := by exact_mod_cast (show 0<δ by omega)
  let W := ((n:ℝ)+1)*L^n
  have wp : 0<W := mul_pos den (zero_lt_one.trans_le lPow)
  let m := ⌈(δ:ℝ)/W⌉₊
  let t := ⌊D*L^n⌋₊
  let Q := M*L^e
  have hm : 0<m := Nat.ceil_pos.mpr (div_pos dp wp)
  have mt : (δ:ℝ)≤m*W := (div_le_iff₀ wp).mp (Nat.le_ceil _)
  have small (μ : ℕ) (hμ : μ<m) : ((n:ℝ)+1)*μ*L^n≤δ := by
    have val := (le_div_iff₀ wp).mp (Nat.lt_ceil.mp hμ).le
    dsimp only [W] at val
    linarith only [val]
  have fitT : (t:ℝ)≤D*L^n := Nat.floor_le (mul_nonneg (zero_le_one.trans dOne) (zero_le_one.trans lPow))
  have oneT : 1≤t := Nat.le_floor (by simpa only [Nat.cast_one] using dOne.trans dL)
  have proper : t<δ := by exact_mod_cast fitT.trans_lt large
  have highFit : (n+2)*δ<m*(t+1) := by
    have pad := Nat.lt_floor_add_one (D*L^n)
    have lower := mul_le_mul_of_nonneg_left mt (show (0:ℝ)≤n+2 by positivity)
    have upper := mul_lt_mul_of_pos_left pad (show (0:ℝ)<m by exact_mod_cast hm)
    have adjust : ((n:ℝ)+2)*W≤D*L^n := by
      apply (show ((n:ℝ)+2)*W=(((n:ℝ)+1)*(n+2))*L^n from by dsimp only [W]; ring).le.trans
      exact mul_le_mul_of_nonneg_right (by dsimp only [D]; nlinarith only [mul_nonneg den.le (show (0:ℝ)≤n+2 by positivity)])
        (zero_le_one.trans lPow)
    have mid := mul_le_mul_of_nonneg_left adjust (Nat.cast_nonneg m (α:=ℝ))
    exact_mod_cast (show ((n:ℝ)+2)*δ<(m:ℝ)*(t+1) by linarith only [lower,mid,upper])
  obtain ⟨S,num,primes,budget⟩ := select B bTwo
  have qp : 0≤Q := mul_nonneg (zero_le_one.trans mOne) (pow_nonneg (zero_le_one.trans lOne) _)
  let base := ((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A
  have pos : 0≤base := by dsimp only [base]; positivity [Real.log_nonneg (show (1:ℝ)≤2 by norm_num),Real.log_nonneg aOne]
  have lb : 0≤Real.log B := Real.log_nonneg (by linarith)
  have norm (P) (hP : P∈S) : 4*(base+Real.log B)<L*Real.log P.absNorm := calc
    _ ≤ L*(4*(base+1)) := by dsimp only [L]; nlinarith only [mul_nonneg pos lb]
    _ < _ := mul_lt_mul_of_pos_left (primes P hP).2.2 (zero_lt_one.trans_le lOne)
  obtain ⟨cuts,bound,forms,cover⟩ := hypersurface_residueCoverAtScale model hom dim degree aOne bTwo lOne qp
    hm proper highFit small S num (fun P hP ↦ ⟨(primes P hP).1,(primes P hP).2.1,norm P hP⟩)
    (budget t oneT fitT)
  refine ⟨cuts,bound.trans ?_,forms,cover⟩
  have cost : Q*(2*Q)^(n+2)=2^(n+2)*M^(n+3)*L^κ := by
    rw [mul_pow,show Q*(2^(n+2)*Q^(n+2))=2^(n+2)*Q^(n+3) by rw [pow_succ Q (n+2)]; ring]
    dsimp only [Q,κ]; rw [mul_pow,←pow_mul]; ring
  change _ ≤ (1+2^(n+2)*M^(n+3))*L^κ
  rw [cost,add_mul,one_mul]
  exact add_le_add (one_le_pow₀ lOne) le_rfl

end DimensionGrowth
