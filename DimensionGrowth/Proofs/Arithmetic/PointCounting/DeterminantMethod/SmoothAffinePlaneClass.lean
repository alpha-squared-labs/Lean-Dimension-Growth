/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.AffinePlaneStandardWeights
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.AffinePlaneHilbertBudget
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.SmoothPlanePrimeSections
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic

/-! At a smooth reduction of an integral point on the first affine chart,
use the lift with first coordinate one in the determinant. Only the actual
affine degrees of its columns contribute to the archimedean bound. -/

@[expose] public noncomputable section
open NumberField MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth

/-- Points whose representative normalized at the first coordinate lies in
the original relative integral box. -/
def firstIntegralChart {K : Type} [Field K] [NumberField K] {n : ℕ}
    (B : ℝ) : Set (Point K (n+1)) :=
  {p | p.rep 0≠0 ∧ firstChartCoordinates p.rep∈integralBox K n B}

/-- Normalize a balanced integral representative at its first coordinate.
The scalar relating the two lifts is integral, even above primes where
the balanced representative was initially selected in a different chart. -/
theorem PlaneCurveIntegralFrame.firstIntegralLift {K : Type} [Field K] [NumberField K]
    {δ : ℕ} {A B : ℝ} {F : Poly K 3} (model : PlaneCurveIntegralFrame F δ A)
    (p : Point K 3) (chart : p∈firstIntegralChart B) :
    ∃ y : Vec (𝓞 K) 2, (algebraMap (𝓞 K) K) ∘ y=firstChartCoordinates p.rep ∧
      (∀ i, integralWidth (y i:K) B) ∧ model.x p=model.x p 0 • Fin.cons 1 y := by
  let u := firstChartCoordinates p.rep
  let y (i : Fin 2) : 𝓞 K := ⟨u i,chart.2.1 i⟩
  refine ⟨y,rfl,fun i ↦ ⟨chart.2.1 i,chart.2.2 i⟩,?_⟩
  obtain ⟨a,na,lift⟩ := model.lifts p
  let φ := algebraMap (𝓞 K) K
  have expanded : φ ∘ model.x p=(a*p.rep 0) • Fin.cons 1 u := by
    rw [show φ ∘ model.x p=a • p.rep from lift]
    exact (congrArg (a • ·) (firstChartCoordinates_rep p.rep chart.1)).trans (smul_smul ..)
  have first : φ (model.x p 0)=a*p.rep 0 := by
    simpa only [Function.comp_apply,Pi.smul_apply,Fin.cons_zero,smul_eq_mul,mul_one] using congrFun expanded 0
  funext j
  cases j using Fin.cases with
  | zero => simp
  | succ i =>
    apply RingOfIntegers.coe_injective (K:=K)
    change φ (model.x p i.succ)=φ (model.x p 0 * y i)
    rw [map_mul,first]
    exact congrFun expanded i.succ

/-- A proper homogeneous section for the original points in a single
smooth class, at the affine norm threshold. -/
theorem smoothAffinePlane_hilbertClassEquation {K k : Type} [Field K] [NumberField K] [Field k]
    {δ t : ℕ} {A B : ℝ} {F : Poly K 3} (model : PlaneCurveIntegralFrame F δ A)
    (hom : F.IsHomogeneous δ) (irr : Irreducible F) (dTwo : 2≤δ) (large : δ≤t) (bOne : 1≤B)
    (red : 𝓞 K →+* k) (surj : Function.Surjective red) (hp : RingHom.ker red≠⊥)
    (b : Vec k 3) (nb : b≠0) (smooth : ∃ j, eval b (pderiv j (MvPolynomial.map red model.equation))≠0)
    (T : Finset (Point K 3)) (on : ∀ p∈T, p∈hypersurface F)
    (chart : ∀ p∈T, p∈firstIntegralChart B)
    (repr : ∀ p∈T, ∃ a : k, a≠0 ∧ red ∘ model.x p=a • b)
    (budget : let s := (t+2).choose 2-(t-δ+2).choose 2
      ∀ w : ℕ, (w:ℝ)≤δ*(t:ℝ)*(t+1)/2 →
        (s.factorial:ℝ)^finrank ℚ K*B^w<((RingHom.ker red).absNorm:ℝ)^(s.choose 2)) :
    ∃ H : Poly K 3, H.IsHomogeneous t ∧ ¬F∣H ∧ ∀ p∈T, p∈hypersurface H := by
  let φ := algebraMap (𝓞 K) K
  choose y coordinates width scale using fun p : T ↦ model.firstIntegralLift p.val (chart p.val p.property)
  let z (p : T) : Vec (𝓞 K) 3 := Fin.cons 1 (y p)
  let c (p : T) := model.x p.val 0
  have redScale (p : T) : red ∘ model.x p.val=red (c p) • (red ∘ z p) := by
    conv_lhs => rw [scale p]
    exact funext fun j ↦ map_mul red _ _
  have cp (p : T) : red (c p)≠0 := by
    obtain ⟨a,na,h⟩ := repr p.val p.property
    exact fun zero ↦ (smul_ne_zero na nb) (h.symm.trans (by rw [redScale,zero,zero_smul]))
  have reduction (p : T) : ∃ a : k, a≠0 ∧ red ∘ z p=a • b := by
    obtain ⟨a,na,h⟩ := repr p.val p.property
    refine ⟨(red (c p))⁻¹*a,mul_ne_zero (inv_ne_zero (cp p)) na,?_⟩
    rw [←smul_smul,←h,redScale,smul_smul,inv_mul_cancel₀ (cp p),one_smul]
  have vanish (p : T) : eval (z p) model.equation=0 := by
    have eq := model.point_on hom p.val (on p.val p.property)
    rw [scale p,model.homogeneous.eval_smul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (fun h ↦ cp p ((congrArg red h).trans red.map_zero)))
  let s := (t+2).choose 2-(t-δ+2).choose 2
  let u (p : T) := φ ∘ y p
  rcases affinePlaneEquation_or_weightedMinor (firstChart 1 F) (firstChart_degree_of_irreducible hom irr dTwo)
    dTwo large u with ⟨G,dg,proper,zero⟩ | ⟨rows,cols,nz,weight⟩
  · let H := homogenized G t
    have hH : H.IsHomogeneous t := homogenized_homogeneous ..
    have recover : firstChart 1 H=G := MvPolynomial.funext fun v ↦
      (firstChart_eval ..).trans (homogenized_atOne G dg v)
    refine ⟨H,hH,fun dvd ↦ proper (map_dvd (MvPolynomial.map (algebraMap K (Alg K)))
      (recover ▸ map_dvd (firstChart (1:K)) dvd)),?_⟩
    intro p hT
    have val := zero ⟨p,hT⟩
    change eval (φ ∘ y ⟨p,hT⟩) G=0 at val
    rw [coordinates] at val
    change eval p.rep H=0
    calc
      _ = eval (p.rep 0 • Fin.cons 1 (firstChartCoordinates p.rep)) H :=
        congrArg (fun q ↦ eval q H) (firstChartCoordinates_rep p.rep (chart p hT).1)
      _ = 0 := by rw [hH.eval_smul,homogenized_atOne G dg,val,mul_zero]
  · let p (j : Fin s) := projectiveChartMonomial (𝓞 K) (cols j)
    have entry (i j : Fin s) : eval (z (rows i)) (p j)=eval (y (rows i)) (monomial (cols j).val 1) := by
      simp only [p,projectiveChartMonomial_eval,projectiveChartEntry,z,Fin.cons_zero,one_pow,one_mul,Fin.tail_cons]
    have size (i j : Fin s) : integralWidth (eval (z (rows i)) (p j):K) (B^(cols j).val.degree) := by
      rw [entry]
      simpa only [monomialWidth,Finset.prod_pow_eq_pow_sum,←Finsupp.degree_eq_sum] using
        integralMonomial_width (fun _ ↦ B) (y (rows i)) (width (rows i)) (cols j).val
    have det := smoothPlaneCurve_det_zero red surj hp model.equation model.homogeneous (z ∘ rows)
      (fun i ↦ vanish (rows i)) b nb (fun i ↦ reduction (rows i)) smooth p
      (fun _ ↦ projectiveChartMonomial_homogeneous ..) (fun j ↦ B^(cols j).val.degree)
      (fun _ ↦ pow_nonneg (zero_le_one.trans bOne) _) size
      (by simpa only [Finset.prod_pow_eq_pow_sum] using budget _ weight)
    let D := of fun i j ↦ eval (z (rows i)) (p j)
    have mat : (affineEvaluationMatrix (u ∘ rows) t).submatrix id cols=D.map φ := by
      ext i j
      change eval (φ ∘ y (rows i)) (monomial (cols j).val 1)=φ (eval (z (rows i)) (p j))
      rw [entry,map_eval,map_monomial,φ.map_one]
    have mapped : (D.map φ).det=φ D.det := (φ.map_det D).symm
    exact (nz (by rw [rowMinor,mat,mapped,show D.det=0 from det,φ.map_zero])).elim

end DimensionGrowth
