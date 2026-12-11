/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.BCKAffineSurfaceReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.UniformSurfaceRepeatedLines
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.AffineCurveLogBudget
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.CoarseCoefficientCutoff
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeLogSurfaces
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! The remaining determinant-method input is an auxiliary cut for integral
points on ternary affine surfaces of variable degree. Bézout and the
degree-uniform curve and repeated-line estimates account for every component
of such a cut in the original chart. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- A proper auxiliary section in the original affine chart. The factor of
B is only its square root, even when the degree and the equation vary. -/
def polynomialAffineSurfaceCut (K : Type) [Field K] [NumberField K] (D : ℕ) : Prop :=
  ∃ (A : ℝ) (q v : ℕ), 0<A ∧ ∀ {d : ℕ} (f : Poly K 3) (B : ℝ), D<d →
    f.totalDegree=d → geoForm d (homogeneousComponent d f) → 2≤B →
    ∃ (m : ℕ) (H : Poly K 4), (m:ℝ)≤A*((d:ℝ)+1)^q*B^(1/2:ℝ)*(Real.log (3*B))^v ∧
      H.IsHomogeneous m ∧ ¬ dilatedHomogenization f d 1 0 ∣ H ∧
      ∀ x∈zeroBox f B, eval (Fin.snoc x 1) H=0

theorem polynomialAffineSurfaceBound_of_cut (K : Type) [Field K] [NumberField K]
    (D : ℕ) (cutoff : 3≤D) (cuts : polynomialAffineSurfaceCut K D) : polynomialAffineSurfaceBound K D := by
  obtain ⟨A,q,v,ap,cut⟩ := cuts
  obtain ⟨κ,budget⟩ := affineNonlinearCurveLogBudget K
  obtain ⟨a,pa,nonlinear⟩ := budget (1/2) 1 le_rfl one_pos
  obtain ⟨b,pb,lines⟩ := variableDegreeAffineSurface_repeatedLines K
  let M := max 1 A
  have mo : 1≤M := le_max_left ..
  have mp := zero_lt_one.trans_le mo
  let c := a*M^2*(1+2*M)^κ
  have cp : 0<c := by dsimp only [c]; positivity
  let Q := 4+(q+2)*(κ+2)
  let V := 1+2*v+(v+1)*κ
  refine ⟨b+M+c,Q,V,by positivity,?_⟩
  intro d f B beyond deg top big
  obtain ⟨m,H,cap,hom,proper,on⟩ := cut f B beyond deg top big
  let F := dilatedHomogenization f d 1 0
  have geo : geoForm d F := dilatedHomogenization_geo top one_ne_zero 0
  have boundary : freezeTrailing (m:=3) (0:Vec K 1) F=homogeneousComponent d f := by
    simp only [F,dilatedHomogenization_boundary,one_pow,map_one,one_mul]
  obtain ⟨r,I,δ,total,prime,pos,degree,inside,parts⟩ := surfaceSection_curveFamily geo (by omega) hom proper
  let P := (d:ℝ)+1
  let L := Real.log (3*B)
  let S := M*P^(q+1)*L^v
  let T := S^2*B
  let W := P^Q*B*L^V
  have po : 1≤P := by dsimp only [P]; linarith only [Nat.cast_nonneg d (α:=ℝ)]
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lo : 1≤L := (by linarith [Real.log_three_gt_d9] : (1:ℝ)≤Real.log 3).trans
    (Real.log_le_log (by norm_num) (by linarith))
  have so : 1≤S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le mo (one_le_pow₀ po)) (one_le_pow₀ lo)
  have sp := zero_lt_one.trans_le so
  have bt : B≤T := le_mul_of_one_le_left bp.le (one_le_pow₀ so)
  have tBig : 2≤T := big.trans bt
  have scale : T^(1/2:ℝ) = S*B^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow, show T=S^2*B from rfl, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq sp.le,
      Real.sqrt_eq_rpow]
  have sum : (∑ i, (δ i:ℝ)) ≤ T^(1/2:ℝ) := calc
    _ ≤ (m:ℝ)*(d:ℝ) := by exact_mod_cast total
    _ ≤ (A*P^q*B^(1/2:ℝ)*L^v)*P := mul_le_mul cap (by dsimp only [P]; linarith) (Nat.cast_nonneg _)
      (by positivity)
    _ ≤ (M*P^q*B^(1/2:ℝ)*L^v)*P := by gcongr; exact le_max_right .. 
    _ = _ := by rw [scale]; dsimp only [S]; rw [pow_succ]; ring
  have logT : Real.log (3*T) ≤ (1+2*M)*P^(q+1)*L^(v+1) := by
    rw [show 3*T=(3*B)*(S^2) by dsimp only [T]; ring, Real.log_mul (by positivity) (pow_ne_zero _ sp.ne'),
      Real.log_pow, Nat.cast_ofNat]
    have self := Real.log_le_self sp.le
    have lsmall : L ≤ P^(q+1)*L^(v+1) :=
      ((by simpa only [pow_one] using pow_le_pow_right₀ lo (by omega : 1≤v+1)) : L≤L^(v+1)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ po))
    have slarge : S ≤ M*P^(q+1)*L^(v+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ lo (Nat.le_succ v)) (by positivity)
    change L+2*Real.log S ≤ _
    linarith only [lsmall,self,slarge]
  have tlog : 1≤Real.log (3*T) := lo.trans (Real.log_le_log (by positivity) (by linarith))
  have pad (u j : ℕ) (up : u≤Q) (jp : j≤V) : P^u*B*L^j ≤ W := by
    dsimp only [W]
    gcongr
  have β : (q+1)*(κ+2)≤Q := by dsimp only [Q]; nlinarith only [Nat.zero_le (κ+2)]
  have high := nonlinear T tBig r I δ prime degree (show (∑ i, (δ i:ℝ)) ≤ 1*T^(1/2:ℝ)*Real.log (3*T) by
    rw [one_mul]; exact sum.trans (le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) tlog))
  have highCost : a*T^(2*(1/2:ℝ))*(Real.log (3*T))^κ ≤ c*W := calc
    _ ≤ a*T*((1+2*M)*P^(q+1)*L^(v+1))^κ := by
      rw [show 2*(1/2:ℝ) = 1 by norm_num,Real.rpow_one]
      gcongr
    _ = c*(P^((q+1)*(κ+2))*B*L^(2*v+(v+1)*κ)) := by
      dsimp only [T,S,c]
      simp only [mul_pow,←pow_mul,Nat.mul_add,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pad _ _ β (by dsimp only [V]; omega)) cp.le
  have eachOne : (r:ℝ) ≤ ∑ i, (δ i:ℝ) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ (show (1:ℝ)≤δ i by exact_mod_cast pos i))
  have singleCost : (r:ℝ)*d ≤ M*W := calc
    _ ≤ (S*B^(1/2:ℝ))*P := mul_le_mul ((eachOne.trans sum).trans_eq scale) (by dsimp only [P];linarith)
      (Nat.cast_nonneg _) (by positivity)
    _ ≤ (S*B)*P := by
      gcongr
      exact (Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (1/2:ℝ)≤1)).trans_eq (Real.rpow_one B)
    _ = M*(P^(q+2)*B*L^v) := by dsimp only [S]; rw [show q+2=(q+1)+1 by omega,pow_succ P (q+1)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pad _ _ (by dsimp only [Q]; nlinarith) (by dsimp only [V]; omega)) mp.le
  have low := (affineLinearExceptions_of_degree F geo.1 (by omega) B r I δ prime degree inside).weaken singleCost
  have lineCost : b*(d:ℝ)^4*B*Real.log (3*B) ≤ b*W := by
    calc
      _ = b*((d:ℝ)^4*B*L^1) := by rw [pow_one]; ring
      _ ≤ b*(P^4*B*L^1) := by gcongr; dsimp only [P]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (pad _ _ (by dsimp only [Q]; omega) (by dsimp only [V]; omega)) pb.le
  have many := (lines (by omega : 3≤d) F geo.1 geo.irreducible (boundary ▸ top) B big).weaken lineCost
  have cover := (many.union low).union (high.weaken highCost)
  apply (cover.subset ?_).weaken (by dsimp only [W,P,L]; exact le_of_eq (by ring))
  intro x hx
  by_cases repeatPt : x∈repeatedAffineLinePoints F B
  · exact Or.inl (Or.inl repeatPt)
  have nz : Fin.snoc (α:=fun _ ↦ K) x 1≠0 := fun eq ↦ (one_ne_zero : (1:K)≠0)
    (by simpa only [Fin.snoc_last,Pi.zero_apply] using congrFun eq (Fin.last 3))
  have fx : eval (Fin.snoc x 1) F=0 := by
    simpa only [F,dilationVector,sub_zero,Fin.append_right_eq_snoc,one_pow,one_mul,hx.2] using
      dilatedHomogenization_chart f deg.le 1 0 x
  obtain ⟨i,hit⟩ := parts _ nz fx (on x hx)
  by_cases two : 2≤δ i
  · exact Or.inr ⟨⟨hx.1.1,fun j v ↦ (hx.1.2 j v).trans bt⟩,i,two,hit⟩
  · exact Or.inl (Or.inr ⟨hx.1,repeatPt,i,by have := pos i; omega,hit⟩)

/-- The variable-degree auxiliary section estimate implies `Claim.publishedCounting`. -/
theorem publishedCounting_of_polynomialSurfaceCuts (D : ℕ) (cutoff : 3≤D)
    (cuts : ∀ (K : Type) [Field K] [NumberField K], polynomialAffineSurfaceCut K D) :
    Claim.publishedCounting :=
  publishedCounting_of_polynomialAffineSurfaces D cutoff fun K _ _ ↦
    polynomialAffineSurfaceBound_of_cut K D cutoff (cuts K)

end DimensionGrowth
