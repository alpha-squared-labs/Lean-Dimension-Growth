/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Interpolation.HighMultiplicityInterpolation
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.HighMultiplicityPrimeBudget
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverEvaluation
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.PlaneIntersection
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic

/-! Binyamini–Cluckers–Kato, Proposition 11, high-multiplicity branch.
The same model, balanced representatives and dyad apply to every point
of the original relative-height ball, with constants independent of
the varying degree and all coefficients. -/

@[expose] public noncomputable section
open MvPolynomial NumberField
open scoped Classical BigOperators
namespace DimensionGrowth

private theorem tupleReduction_nonzero {K ι : Type} [Field K] [NumberField K] {z : ι → 𝓞 K}
    (nz : z≠0) (P : Ideal (𝓞 K)) (small : (Ideal.span (Set.range z)).absNorm<P.absNorm) :
    Ideal.Quotient.mk P ∘ z≠0 := by
  intro zero
  let J := Ideal.span (Set.range z)
  have nJ : J≠⊥ := by
    intro bot
    apply nz
    funext i
    exact Ideal.mem_bot.mp (bot ▸ (Ideal.subset_span (Set.mem_range_self i) : z i∈J))
  have incl : J≤P := Ideal.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact (Ideal.Quotient.eq_zero_iff_mem).mp (congrFun zero i))
  exact small.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nJ))
    (Ideal.absNorm_dvd_absNorm_of_le incl))

/-- A model fixed before the height and all primes. The bound for
the norms of the coefficient and coordinate contents is independent
of the degree and the point. -/
structure HypersurfaceIntegralFrame {K : Type} [Field K] [NumberField K] {n : ℕ} (F : Poly K n) (δ : ℕ) (A : ℝ) where
  equation : Poly (𝓞 K) n
  represents : ∃ e : Kˣ, MvPolynomial.map (algebraMap (𝓞 K) K) equation=(e:K) • F
  homogeneous : equation.IsHomogeneous δ
  equationReduction : ∀ P : Ideal (𝓞 K), A<P.absNorm → MvPolynomial.map (Ideal.Quotient.mk P) equation≠0
  x : Point K n → Vec (𝓞 K) n
  lifts : ∀ p, ∃ a : K, a≠0 ∧ (algebraMap (𝓞 K) K) ∘ x p=a • p.rep
  width : ∀ p i, integralWidth (x p i : K) (A*p.mulHeight)
  pointReduction : ∀ P : Ideal (𝓞 K), A<P.absNorm → ∀ p, Ideal.Quotient.mk P ∘ x p≠0

theorem hypersurfaceIntegralFrames (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ A≥(1:ℝ), ∀ {δ : ℕ} (F : Poly K n), F.IsHomogeneous δ → F≠0 → Nonempty (HypersurfaceIntegralFrame F δ A) := by
  obtain ⟨C,cOne,balance⟩ := cubicFrame_balanceCoefficients K
  obtain ⟨D,dOne,points⟩ := projectiveCover_pointModel K
  let A := max C D
  have cA : C≤A := le_max_left ..
  have dA : D≤A := le_max_right ..
  refine ⟨A,cOne.trans cA,?_⟩
  intro δ F hom nz
  obtain ⟨s,width⟩ := balance n F
  let f := (s:K) • F
  have form : f.IsHomogeneous δ := by rw [show f=(s:K) • F from rfl,smul_eq_C_mul]; exact hom.C_mul _
  have fh : coeffHeight f=coeffHeight F := Finsupp.mulHeight_smul F.coeff s.ne_zero
  have H : 1≤C*coeffHeight F := one_le_mul_of_one_le_of_one_le cOne (Height.one_le_mulHeight _)
  obtain ⟨Q,eq,hQ,_⟩ := integralFormModel f form H width
  have nQ : Q≠0 := fun h ↦ smul_ne_zero s.ne_zero nz (eq.symm.trans (by simp [h]))
  have content := projectiveCoefficient_contentWidth Q nQ H (eq ▸ width)
  rw [eq,fh,mul_comm C] at content
  have cap : ((affineCoefficientIdeal Q).absNorm:ℝ)≤C := le_of_mul_le_mul_left content
    (zero_lt_one.trans_le (Height.one_le_mulHeight _))
  choose x lifts small primitive using fun p : Point K n ↦ points p
  refine ⟨⟨Q,⟨s,eq⟩,hQ,?_,x,lifts,?_,?_⟩⟩
  · intro P above zero
    have ncoeff : (fun d ↦ Q.coeff d)≠0 := by
      obtain ⟨d,hd⟩ := exists_coeff_ne_zero nQ
      exact fun hf ↦ hd (congrFun hf d)
    have high : (Ideal.span (Set.range Q.coeff)).absNorm<P.absNorm := by exact_mod_cast cap.trans_lt (cA.trans_lt above)
    apply tupleReduction_nonzero ncoeff P high
    funext d
    change Ideal.Quotient.mk P (Q.coeff d)=0
    rw [←coeff_map,zero]; rfl
  · intro p i
    exact ⟨(small p i).1,fun v ↦ ((small p i).2 v).trans (mul_le_mul_of_nonneg_right dA p.mulHeight_pos.le)⟩
  · intro P above p
    obtain ⟨a,na,lift⟩ := lifts p
    have nx : x p≠0 := fun h ↦ smul_ne_zero na p.rep_ne_zero (lift.symm.trans (by rw [h]; rfl))
    exact tupleReduction_nonzero nx P (by exact_mod_cast (primitive p).trans_lt (dA.trans_lt above))

/-- The plane-curve specialization of the common integral frame. -/
abbrev PlaneCurveIntegralFrame {K : Type} [Field K] [NumberField K] (F : Poly K 3) (δ : ℕ) (A : ℝ) :=
  HypersurfaceIntegralFrame F δ A

theorem planeCurveIntegralFrames (K : Type) [Field K] [NumberField K] :
    ∃ A≥(1:ℝ), ∀ {δ : ℕ} (F : Poly K 3), F.IsHomogeneous δ → F≠0 → Nonempty (PlaneCurveIntegralFrame F δ A) := by
  exact hypersurfaceIntegralFrames K 3

variable {K : Type} [Field K] [NumberField K]

theorem HypersurfaceIntegralFrame.point_on {n δ : ℕ} {A : ℝ} {F : Poly K n}
    (model : HypersurfaceIntegralFrame F δ A) (hom : F.IsHomogeneous δ)
    (p : Point K n) (on : p∈hypersurface F) : eval (model.x p) model.equation=0 := by
  let f := algebraMap (𝓞 K) K
  obtain ⟨s,eq⟩ := model.represents
  obtain ⟨a,_,lift⟩ := model.lifts p
  apply (map_eq_zero_iff f RingOfIntegers.coe_injective).mp
  rw [MvPolynomial.map_eval,eq,lift,smul_eq_C_mul,map_mul,eval_C,hom.eval_smul]
  change eval p.rep F=0 at on
  rw [on,mul_zero,mul_zero]

variable {δ : ℕ} {A : ℝ} {F : Poly K 3}

theorem PlaneCurveIntegralFrame.point_on (model : PlaneCurveIntegralFrame F δ A) (hom : F.IsHomogeneous δ)
    (p : Point K 3) (on : p∈hypersurface F) : eval (model.x p) model.equation=0 := by
  exact HypersurfaceIntegralFrame.point_on model hom p on

def PlaneCurveIntegralFrame.highPoints (model : PlaneCurveIntegralFrame F δ A) (B Q : ℝ) (m : ℕ) : Set (Point K 3) :=
  {p | p∈atHeight (hypersurface F) B ∧ ∀ I (hI : I∈primeDyad K Q),
    residueOrderAtLeast I (hI.2.1.isMaximal hI.1) model.equation (model.x p) m}

/-- For all degrees and coefficients over each fixed number field,
one degree-⌊3(1+log B)⌋ form contains every original point high at
all the selected primes. Below the original irreducible degree the
number of these points is at most δ⌊3(1+log B)⌋. -/
theorem planeHighMultiplicity_global (K : Type) [Field K] [NumberField K] :
    ∃ A≥(1:ℝ), ∃ M≥(2:ℝ), ∀ {δ : ℕ} (F : Poly K 3), F.IsHomogeneous δ → F≠0 →
      ∃ model : PlaneCurveIntegralFrame F δ A, ∀ B : ℝ, 2≤B → let L := 1+Real.log B; let Q := M*L^4
        let t := ⌊3*L⌋₊; A<Q ∧ L<Q ∧ ∀ m : ℕ, 0<m → (δ:ℝ)≤m*L →
          ∃ G : Poly K 3, G≠0 ∧ G.IsHomogeneous t ∧ model.highPoints B Q m ⊆ hypersurface G ∧
            (Irreducible F → t<δ → (model.highPoints B Q m).ncard ≤ δ*t) := by
  obtain ⟨A,one,models⟩ := planeCurveIntegralFrames K
  obtain ⟨M,two,budgets⟩ := highMultiplicity_primeBudget K A one
  refine ⟨A,one,M,two,?_⟩
  intro δ F hom nf
  obtain ⟨model⟩ := models F hom nf
  refine ⟨model,?_⟩
  intro B big L Q t
  obtain ⟨large,window,budget⟩ := budgets B big
  refine ⟨large,window,?_⟩
  intro m hm cutoff
  have lOne : 1≤L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have tOne : 1≤t := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have tFit : (t:ℝ)≤3*L := Nat.floor_le (by linarith)
  have fits : 3*δ<m*(t+1) := by
    have fl : 3*L<(t:ℝ)+1 := Nat.lt_floor_add_one _
    have lt := mul_lt_mul_of_pos_left fl (Nat.cast_pos.mpr hm : (0:ℝ)<m)
    exact_mod_cast (show 3*(δ:ℝ)<(m:ℝ)*((t:ℝ)+1) by linarith only [lt,cutoff])
  let S := (primeDyad_finite K Q).toFinset
  have prime (P) (hP : P∈S) := (primeDyad_finite K Q).mem_toFinset.mp hP
  let X := model.highPoints B Q m
  have finite : X.Finite := (atHeight_finite (hypersurface F) B).subset (fun p hp ↦ hp.1)
  let _ : Fintype X := finite.fintype
  have bounded (p : X) (i : Fin 3) : integralWidth (model.x p.val i : K) (A*B) := by
    have w := model.width p.val i
    exact ⟨w.1,fun v ↦ (w.2 v).trans (mul_le_mul_of_nonneg_left p.property.1.2 (zero_le_one.trans one))⟩
  obtain ⟨G,nG,hG,van⟩ := highMultiplicity_globalInterpolation model.equation model.homogeneous hm fits
    (fun p : X ↦ model.x p.val) (A*B) (mul_nonneg (zero_le_one.trans one) (by linarith)) bounded S
    (fun P hP ↦ (prime P hP).2.1.isMaximal (prime P hP).1) (fun P hP ↦ (prime P hP).1)
    (fun P hP ↦ model.equationReduction P (large.trans_le (prime P hP).2.2.1))
    (fun P hP p ↦ p.property.2 P (prime P hP)) (budget t tOne tFit)
  have covers : X ⊆ hypersurface G := by
    intro p hp
    have zero := van ⟨p,hp⟩
    obtain ⟨a,na,lift⟩ := model.lifts p
    change eval ((algebraMap (𝓞 K) K) ∘ model.x p) G=0 at zero
    rw [lift,hG.eval_smul] at zero
    exact (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ na)
  refine ⟨G,nG,hG,covers,?_⟩
  intro irreducible smaller
  have proper : ¬ F∣G := fun dvd ↦ smaller.not_ge ((hom.totalDegree nf).symm.trans_le
    ((totalDegree_le_of_dvd_of_isDomain dvd nG).trans hG.totalDegree_le))
  rw [Set.ncard_eq_toFinset_card X finite]
  exact projectivePlaneIntersection_card hom irreducible hG proper finite.toFinset
    (fun p hp ↦ (finite.mem_toFinset.mp hp).1.1) (fun p hp ↦ covers (finite.mem_toFinset.mp hp))

end DimensionGrowth
