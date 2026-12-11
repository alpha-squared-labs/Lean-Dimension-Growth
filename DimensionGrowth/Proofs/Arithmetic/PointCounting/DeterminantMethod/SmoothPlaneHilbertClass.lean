/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.HighMultiplicityPlanePoints
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverLocalJets
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverMinorNorm
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic

/-! Proper sections in a smooth residue class at the plane curve's
actual Hilbert rank, allowing interpolation degree above the curve degree. -/

public noncomputable section
open Module MvPolynomial NumberField Matrix
open scoped Classical
namespace DimensionGrowth

/-- Each smooth class has one proper section of degree t+1 under
the binomial prime-power budget for the Hilbert rank. The auxiliary
degree need not be smaller than the curve degree. -/
theorem smoothPlane_hilbertClassEquation {K k : Type} [Field K] [NumberField K] [Field k]
    {δ t : ℕ} {A B : ℝ} {F : Poly K 3} (model : PlaneCurveIntegralFrame F δ A)
    (hom : F.IsHomogeneous δ) (irr : Irreducible F) (dTwo : 2≤δ) (large : δ≤t)
    (aOne : 1≤A) (bOne : 1≤B) (red : 𝓞 K →+* k) (surj : Function.Surjective red)
    (hp : RingHom.ker red≠⊥) (b : Vec k 3) (nb : b≠0)
    (smooth : ∃ j, eval b (pderiv j (MvPolynomial.map red model.equation))≠0)
    (T : Finset (Point K 3)) (height : ∀ p∈T, p∈atHeight (hypersurface F) B)
    (repr : ∀ p∈T, ∃ a : k, a≠0 ∧ red ∘ model.x p=a • b)
    (budget : let s := (t+2).choose 2-(t-δ+2).choose 2
      (s.factorial:ℝ)^finrank ℚ K*(A*B)^(t*s)<((RingHom.ker red).absNorm:ℝ)^(s.choose 2)) :
    ∃ H : Poly K 3, H.IsHomogeneous (t+1) ∧ ¬F∣H ∧ ∀ p∈T, p∈hypersurface H := by
  let S := T.filter (fun p ↦ p.rep 0≠0)
  let u (p : S) := firstChartCoordinates p.val.rep
  let s := (t+2).choose 2-(t-δ+2).choose 2
  rcases affineEquation_or_evaluationMinor (firstChart 1 F) (firstChart_degree_of_irreducible hom irr dTwo) large u with
    ⟨G,dg,proper,van⟩ | ⟨rows,cols,nz⟩
  · let H := homogenized G t
    have hH : H.IsHomogeneous t := homogenized_homogeneous ..
    have recover : firstChart 1 H=G := MvPolynomial.funext fun y ↦
      (firstChart_eval ..).trans (homogenized_atOne G dg y)
    have notH : ¬F∣H := fun dvd ↦ proper (map_dvd (MvPolynomial.map (algebraMap K (Alg K)))
      (recover ▸ map_dvd (firstChart (1:K)) dvd))
    have notX : ¬F∣X (0:Fin 3) := by
      intro dvd
      have deg := totalDegree_le_of_dvd_of_isDomain dvd (X_ne_zero _)
      rw [hom.totalDegree irr.ne_zero,totalDegree_X] at deg
      omega
    refine ⟨H*X 0,hH.mul (isHomogeneous_X _ _),fun h ↦ (irr.prime.dvd_or_dvd h).elim notH notX,?_⟩
    intro p hT
    change eval p.rep (H*X 0)=0
    rw [map_mul,eval_X]
    by_cases first : p.rep 0=0
    · rw [first,mul_zero]
    have coord := firstChartCoordinates_rep p.rep first
    have zero : eval p.rep H=0 := (congrArg (fun x ↦ eval x H) coord).trans (by
      rw [hH.eval_smul,homogenized_atOne G dg,show eval (firstChartCoordinates p.rep) G=0 from
        van ⟨p,Finset.mem_filter.mpr ⟨hT,first⟩⟩,mul_zero])
    rw [zero,zero_mul]
  · let x (i : Fin s) := model.x (rows i).val
    let p (j : Fin s) := projectiveChartMonomial (𝓞 K) (cols j)
    let φ := algebraMap (𝓞 K) K
    have inside (i : Fin s) : (rows i).val∈T := (Finset.mem_filter.mp (rows i).property).1
    have width (i : Fin s) (j : Fin 3) : integralWidth (x i j:K) (A*B) := by
      have w := model.width (rows i).val j
      exact ⟨w.1,fun v ↦ (w.2 v).trans (mul_le_mul_of_nonneg_left (height _ (inside i)).2 (zero_le_one.trans aOne))⟩
    have w (i j : Fin s) : integralWidth (eval (x i) (p j):K) ((A*B)^t) := by
      rw [show p j=projectiveChartMonomial (𝓞 K) (cols j) from rfl,projectiveChartMonomial_eval]
      exact projectiveChartEntry_width _ (width i) _
    have ab := mul_nonneg (zero_le_one.trans aOne) (zero_le_one.trans bOne)
    have det := smoothPlaneCurve_det_zero red surj hp model.equation model.homogeneous x
      (fun i ↦ model.point_on hom _ (height _ (inside i)).1) b nb (fun i ↦ repr _ (inside i))
      smooth p (fun _ ↦ projectiveChartMonomial_homogeneous ..) (fun _ ↦ (A*B)^t) (fun _ ↦ pow_nonneg ab _) w
      (by simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul] using budget)
    have minor : rowMinor (projectiveChartEvaluation x t) cols=0 := by
      have eq : (projectiveChartEvaluation x t).submatrix id cols=(of fun i j ↦ eval (x i) (p j)) :=
        Matrix.ext fun i j ↦ (projectiveChartMonomial_eval (x i) (cols j)).symm
      rw [rowMinor,eq,det]
    have entry (i : Fin s) : x i 0≠0 := by
      obtain ⟨a,na,lift⟩ := model.lifts (rows i).val
      exact fun z ↦ mul_ne_zero na (Finset.mem_filter.mp (rows i).property).2
        ((congrFun lift 0).symm.trans ((congrArg φ z).trans φ.map_zero))
    have coords (i : Fin s) : firstChartCoordinates (φ ∘ x i)=u (rows i) := by
      obtain ⟨a,na,lift⟩ := model.lifts (rows i).val
      change firstChartCoordinates ((algebraMap (𝓞 K) K) ∘ model.x (rows i).val)=_
      rw [lift,firstChartCoordinates_smul _ na]
    have scaled := projectiveChart_minorScale x entry cols
    change φ (rowMinor (projectiveChartEvaluation x t) cols) =
      (∏ i, (φ (x i 0))^t)*rowMinor (affineEvaluationMatrix (fun i ↦ firstChartCoordinates (φ ∘ x i)) t) cols at scaled
    rw [minor,map_zero,funext coords] at scaled
    have nonzero : (∏ i : Fin s, φ (x i 0)^t)≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦
      pow_ne_zero t ((map_ne_zero_iff φ RingOfIntegers.coe_injective).mpr (entry i)))
    exact ((mul_ne_zero nonzero nz) scaled.symm).elim

end DimensionGrowth
