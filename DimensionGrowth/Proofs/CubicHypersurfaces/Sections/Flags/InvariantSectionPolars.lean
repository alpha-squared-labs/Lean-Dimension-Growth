/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.InvariantVertexMinima
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagFactorHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Nilpotent
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! On an invariant hyperplane the first polar of the cubic along a section
direction is divisible by the given linear equation. A short nonvertex
direction makes the normal height polynomial in the original box width. -/

public noncomputable section
open MvPolynomial Matrix Module
open scoped BigOperators
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Divisibility of a polynomial by the given rational linear equation,
proved by projecting onto its kernel over the field of definition. -/
theorem linForm_dvd_of_vanish [Infinite k] (a : Vec k n) (na : a ≠ 0) (P : Poly k n)
    (van : ∀ x : Vec k n, a ⬝ᵥ x = 0 → eval x P = 0) : linForm a ∣ P := by
  classical
  obtain ⟨j,nj⟩ := Function.ne_iff.mp na
  change a j ≠ 0 at nj
  let u : Vec k n := Pi.single j (a j)⁻¹
  have unit : a ⬝ᵥ u = 1 := by simp [u,nj]
  let L := linForm a
  have value (x : Vec k n) : eval x L = a ⬝ᵥ x := by simp [L,linForm,dotProduct]
  let Z (i : Fin n) : Poly k n := X i - L * C (u i)
  have pull : aeval Z P = 0 := by
    apply MvPolynomial.funext
    intro x
    change aeval (R := k) x (aeval Z P) = _
    rw [comp_aeval_apply, MvPolynomial.aeval_eq_eval, map_zero]
    have coords : (fun i ↦ (aeval x) (Z i)) = x - (a ⬝ᵥ x) • u := by
      funext i
      simp [Z, MvPolynomial.aeval_eq_eval, value]
    rw [coords]
    exact van _ (by rw [dotProduct_sub,dotProduct_smul,unit,smul_eq_mul,mul_one,sub_self])
  let I := Ideal.span {L}
  let q := Ideal.Quotient.mkₐ k I
  have killed : q L = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have same : q.comp (aeval Z) = q := by
    ext i
    simp [Z,killed]
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q P = 0
  exact (DFunLike.congr_fun same P).symm.trans (by change q (aeval Z P) = 0; rw [pull,map_zero])

/-- Restriction to a parameterized affine line commutes with directional
differentiation. The parameter ranges over the field of definition. -/
theorem affineLine_polar_evaluation (F : Poly k n) (x w : Vec k n) :
    ∃ f : Polynomial k, (∀ t : k, f.eval t = eval (x+t • w) F) ∧
      ∀ t : k, f.derivative.eval t = eval (x+t • w) (polar F w) := by
  let A (i) := Polynomial.C (x i) + Polynomial.X * Polynomial.C (w i)
  let f := aeval (R := k) A F
  have evaluate (P : Poly k n) (t : k) :
      (aeval (R := k) A P).eval t = eval (x+t • w) P := by
    change Polynomial.evalRingHom t (eval₂Hom Polynomial.C A P) = _
    rw [map_eval₂Hom,show (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k by ext; simp]
    simp [A,Pi.add_def,Pi.smul_def,smul_eq_mul]
    exact congrArg (fun y : Vec k n ↦ eval y P) (funext fun i ↦ congrArg (x i + ·) (mul_comm (w i) t))
  have deriv : f.derivative = aeval A (polar F w) := by
    rw [show f = _ from rfl, derivative_aeval]
    simp only [A, polar, Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.derivative_mul, one_mul, mul_zero, add_zero, zero_add, map_sum, map_smul,
      Polynomial.smul_eq_C_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm ..
  exact ⟨f,evaluate F, fun t ↦ deriv ▸ evaluate (polar F w) t⟩

/-- A section-invariant direction has zero polar at every point of that
hyperplane. The computation differentiates the translated polynomial
as a univariate polynomial before specializing the parameter. -/
theorem invariantSection_polar_vanish [Infinite k] {F : Poly k n} {H E : Submodule k (Vec k n)}
    (inv : invariantSection F H E) {w : Vec k n} (hw : w ∈ E) {x : Vec k n} (hx : x ∈ H) :
    eval x (polar F w) = 0 := by
  obtain ⟨f,values,slope⟩ := affineLine_polar_evaluation F x w
  have constant : f = Polynomial.C (eval x F) := Polynomial.funext fun t ↦
    (values t).trans ((inv.2.2 x hx _ (E.smul_mem t hw)).trans Polynomial.eval_C.symm)
  simpa [constant] using (slope 0).symm

/-- The first polar has projective coefficient height bounded bilinearly
in the original cubic and the chosen direction. -/
theorem cubicPolar_coefficientHeight (K : Type) [Field K] [NumberField K] (n : ℕ) (positive : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (w : Vec K n), F.IsHomogeneous 3 →
      coeffHeight (polar F w) ≤ C * coeffHeight F * Height.mulHeight w := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, positive⟩⟩
  let D : Finset (Fin n →₀ ℕ) := (Finsupp.finite_of_degree_le 2).toFinset
  let tests (t : D × Fin n) := (lcoeff K t.1.val).comp (pderiv t.2).toLinearMap
  obtain ⟨c,hc,upper⟩ := fixedPolynomialFunctionals_height tests 3
  let M : ℝ := (Nat.card (Fin n) : ℝ)^Height.totalWeight K
  have mp : 0 < M := pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  refine ⟨M*c, mul_pos mp (zero_lt_one.trans_le hc), ?_⟩
  intro F w cubic
  have degree : (polar F w).totalDegree ≤ 2 := (cubicPolar_homogeneous cubic w).totalDegree_le
  have support : (polar F w).support ⊆ D := by
    intro d hd
    simpa only [D,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,Finsupp.degree_eq_sum,
      Finsupp.sum_fintype d (fun _ a ↦ a) (fun _ ↦ rfl)] using (le_totalDegree hd).trans degree
  let A (t : D × Fin n) := tests t F
  have sum (j : D) : (polar F w).coeff j.val = ∑ i, A (j,i)*w i := by
    simp [polar, A, tests, mul_comm]
  have ht : coeffHeight (polar F w) = Height.mulHeight (fun j : D ↦ (polar F w).coeff j.val) :=
    Finsupp.mulHeight_eq_of_support_subset (polar F w).coeff D support
  rw [ht, funext sum]
  refine (Height.mulHeight_linearMap_apply_le A w).trans ?_
  change M * Height.mulHeight A * Height.mulHeight w ≤ _
  exact mul_le_mul_of_nonneg_right (((mul_le_mul_of_nonneg_left (upper F cubic.totalDegree_le) mp.le).trans_eq
    (mul_assoc ..).symm)) (Height.mulHeight_pos _).le

/-- The projective height of the given normal of any rational linear
factor of a nonzero polar is controlled by the original box width. -/
theorem cubicPolarFactor_normalHeight (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (a w : Vec K n) (B : ℝ),
      F.IsHomogeneous 3 → a ≠ 0 → linForm a ∣ polar F w → w ∉ vertex F →
      1 ≤ B → w ∈ integralBox K n B → Height.mulHeight a ≤ C * coeffHeight F * B := by
  obtain ⟨c,hc,polarHeight⟩ := cubicPolar_coefficientHeight K n hn
  obtain ⟨d,hd,factorHeight⟩ := hyperplaneFactor_height K n 2
  refine ⟨d*c, mul_pos (zero_lt_one.trans_le hd) hc, ?_⟩
  intro F a w B cubic na divides nv unit small
  have bound := factorHeight a (polar F w) 1 na nv (cubicPolar_homogeneous cubic w).totalDegree_le
    (by simpa only [pow_one] using divides)
  rw [pow_one] at bound
  have width := height_of_integralWidth w unit fun i ↦ ⟨small.1 i,small.2 i⟩
  calc Height.mulHeight a ≤ d * coeffHeight (polar F w) := bound
    _ ≤ d * (c * coeffHeight F * B) := mul_le_mul_of_nonneg_left
      ((polarHeight F w cubic).trans (mul_le_mul_of_nonneg_left width
        (mul_nonneg hc.le (Height.mulHeight_pos _).le))) (zero_le_one.trans hd)
    _ = _ := by ring

/-- Every hyperplane on which a nonzero first polar vanishes has
polynomially bounded original Plücker height. This also applies to the
second hyperplanes arising from actual differences. -/
theorem polarHyperplane_height (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H : Submodule K (Vec K n)) (w : Vec K n) (B : ℝ),
      F.IsHomogeneous 3 → finrank K H + 1 = n →
      (∀ x ∈ H, eval x (polar F w) = 0) → w ∉ vertex F →
      1 ≤ B → w ∈ integralBox K n B → planeHeight H ≤ C * coeffHeight F * B := by
  obtain ⟨c,hc,bound⟩ := cubicPolarFactor_normalHeight K n hn
  refine ⟨c,hc,?_⟩
  intro F H w B cubic dim van nv unit small
  obtain ⟨a,na,ker,heightH⟩ := hyperplane_normal_height H dim
  have divides := linForm_dvd_of_vanish a na (polar F w) fun x hx ↦
    van x (ker ▸ (show x ∈ LinearMap.ker (dotProductEquiv K _ a) from hx))
  exact heightH.trans (bound F a w B cubic na divides nv unit small)

/-- A nonvertex direction in the original integral box bounds the
Plücker height of the invariant hyperplane. The estimate is uniform
in the equation and section, over every fixed number field. -/
theorem invariantSection_hyperplaneHeight (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E : Submodule K (Vec K n)) (w : Vec K n) (B : ℝ),
      F.IsHomogeneous 3 → invariantSection F H E → w ∈ E → w ∉ vertex F →
      1 ≤ B → w ∈ integralBox K n B → planeHeight H ≤ C * coeffHeight F * B := by
  obtain ⟨C,pos,bound⟩ := polarHyperplane_height K n hn
  exact ⟨C,pos,fun F H E w B cubic inv mem ↦ bound F H w B cubic inv.1
    (fun _ hx ↦ invariantSection_polar_vanish inv mem hx)⟩

/-- No rational hyperplane can be a component of a geometrically
integral cubic. This gives the proper restriction required by DIVFLAG
before any integral image is selected. -/
theorem cubic_proper_on_hyperplane {K : Type} [Field K] [NumberField K] {F : Poly K n}
    (geo : geoForm 3 F) (H : Submodule K (Vec K n)) (dim : finrank K H + 1 = n) :
    ∃ x ∈ H, eval x F ≠ 0 := by
  obtain ⟨a,na,ker,_⟩ := hyperplane_normal_height H dim
  by_contra! van
  have divides := linForm_dvd_of_vanish a na F fun x hx ↦ van x (ker ▸
    (show x ∈ LinearMap.ker (dotProductEquiv K _ a) from hx))
  have homogeneous : (linForm a).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ (isHomogeneous_X K i).C_mul _
  have nz : linForm a ≠ 0 := by
    intro zero
    apply na
    funext i
    have eq := congrArg (eval (Pi.single i (1:K))) zero
    simpa [linForm, Pi.single_apply] using eq
  have degree := homogeneous.totalDegree nz
  obtain ⟨q,eq⟩ := divides
  have notUnit : ¬ IsUnit (linForm a) := fun u ↦ by
    have hu := (isUnit_iff_totalDegree_of_isReduced.mp u).2
    omega
  have uq := (geo.irreducible.isUnit_or_isUnit eq).resolve_left notUnit
  have degq := (isUnit_iff_totalDegree_of_isReduced.mp uq).2
  have degF := geo.1.totalDegree geo.irreducible.ne_zero
  rw [eq] at degF
  have bound := totalDegree_mul (linForm a) q
  omega

end DimensionGrowth
