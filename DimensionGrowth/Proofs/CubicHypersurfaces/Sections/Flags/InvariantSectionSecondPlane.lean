/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantPlaneDifferences
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! The second hyperplane cut out by an actual difference when the
binary quadratic part on the short plane has rank zero. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped BigOperators
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- After fixing one defining equation of the invariant hyperplane,
the residual factors of all first polars depend linearly on their
directions over the ground field. -/
theorem invariantSection_polarFactorMap [Infinite k] {F : Poly k n} {H E : Submodule k (Vec k n)}
    (cubic : F.IsHomogeneous 3) (inv : invariantSection F H E)
    (a : Vec k n) (na : a ≠ 0) (ker : LinearMap.ker (dotProductEquiv k _ a) = H) :
    ∃ L : E →ₗ[k] Vec k n, ∀ v : E, polar F v = linForm a * linForm (L v) := by
  classical
  let Y := linForm a
  have hom : Y.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ (isHomogeneous_X k i).C_mul _
  have inj {b c : Vec k n} (eq : linForm b = linForm c) : b = c := by
    funext i
    apply C_injective (σ := Fin n)
    simpa only [pderiv_linForm] using congrArg (pderiv i) eq
  have ny : Y ≠ 0 := fun zero ↦ na (inj (zero.trans (by simp [linForm])))
  have factors (v : E) : ∃ b : Vec k n, polar F v = Y * linForm b := by
    have divides := linForm_dvd_of_vanish a na (polar F v) fun x hx ↦ invariantSection_polar_vanish inv v.property
      (ker ▸ (show x ∈ LinearMap.ker (dotProductEquiv k _ a) from hx))
    obtain ⟨q,eq⟩ := divides
    obtain ⟨b,coeff⟩ := homogeneous_one (homogeneousComponent_mem 1 q)
    have component : homogeneousComponent 2 (q*Y) = homogeneousComponent 1 q * Y :=
      weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
        (R := k) (w := (1 : Fin n → ℕ)) (f := q) (q := Y) (i := 1) (n := 2) hom (by decide)
    refine ⟨b,?_⟩
    calc
      polar F v = homogeneousComponent 2 (polar F v) := (homogeneousComponent_eq_self (cubicPolar_homogeneous cubic v)).symm
      _ = homogeneousComponent 2 (q*Y) := congrArg _ (eq.trans (mul_comm ..))
      _ = Y*linForm b := component.trans (by rw [coeff,mul_comm])
  choose b factor using factors
  let linear := Fintype.linearCombination k (fun i : Fin n ↦ (X i : Poly k n))
  have rep (v : Vec k n) : linear v = linForm v := by
    change (∑ i, v i • (X i : Poly k n)) = _
    simp only [smul_eq_C_mul,linForm]
  let d := Fintype.linearCombination k (fun i ↦ pderiv i F)
  let L : E →ₗ[k] Vec k n := {
    toFun := b
    map_add' := fun v w ↦ by
      apply inj
      apply mul_left_cancel₀ ny
      calc
        Y*linForm (b (v+w)) = d (v.val+w.val) := (factor _).symm
        _ = d v + d w := d.map_add ..
        _ = Y*(linear (b v)+linear (b w)) := by
          rw [mul_add,rep,rep,← factor,← factor]; rfl
        _ = Y*linForm (b v + b w) := by rw [← map_add,rep]
    map_smul' := fun t v ↦ by
      apply inj
      apply mul_left_cancel₀ ny
      calc
        Y*linForm (b (t • v)) = d (t • v.val) := (factor _).symm
        _ = t • d v := d.map_smul ..
        _ = Y*(t • linear (b v)) := by rw [mul_smul_comm,rep,← factor]; rfl
        _ = Y*linForm (t • b v) := by rw [← map_smul,rep] }
  exact ⟨L,factor⟩

/-- Integrating the constant polar on the actual difference line gives
the rank-zero identity without changing coordinates. -/
theorem rankZero_polarDifference [CharZero k] (F : Poly k n) (u a b x : Vec k n)
    (factor : polar F u = linForm a * linForm b) (ay : a ⬝ᵥ u = 0) (bu : b ⬝ᵥ u = 0) :
    eval (x+u) F - eval x F = (a ⬝ᵥ x)*(b ⬝ᵥ x) := by
  obtain ⟨f,value,slope⟩ := affineLine_polar_evaluation F x u
  let m := (a ⬝ᵥ x)*(b ⬝ᵥ x)
  have form (v z : Vec k n) : eval z (linForm v) = v ⬝ᵥ z := by simp [linForm,dotProduct]
  have deriv : f.derivative = Polynomial.C m := Polynomial.funext fun t ↦ (slope t).trans (by
    simp [factor,form,dotProduct_add,dotProduct_smul,ay,bu,m])
  let g := f - Polynomial.C m * Polynomial.X
  have van : g.derivative = 0 := by simp [g,deriv]
  have constant := Polynomial.eq_C_of_derivative_eq_zero van
  have eq : g.eval 1 = g.eval 0 := by rw [constant,Polynomial.eval_C,Polynomial.eval_C]
  simpa [g,value,m,sub_eq_iff_eq_add,add_comm] using eq

/-- A nonvertex difference from a pair of actual points on the open
cuts out a proper second hyperplane through both points. It contains
the full short plane and has uniformly polynomial Plücker height. -/
theorem rankZero_actualDifference_hyperplane (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H D : Submodule K (Vec K n))
      (a b x z : Vec K n) (B : ℝ), F.IsHomogeneous 3 → 1 ≤ B →
      LinearMap.ker (dotProductEquiv K _ a) = H → D ≤ H →
      x ∈ zeroBox F B → z ∈ zeroBox F B → x ∉ H → z-x ∈ D → z-x ∉ vertex F →
      polar F (z-x) = linForm a * linForm b → (∀ v ∈ D, b ⬝ᵥ v = 0) →
      let J := LinearMap.ker (dotProductEquiv K _ b)
      finrank K J + 1 = n ∧ D ≤ J ∧ ¬ J ≤ H ∧ x ∈ J ∧ z ∈ J ∧
        planeHeight J ≤ C * coeffHeight F * B := by
  obtain ⟨C,cp,height⟩ := polarHyperplane_height K n hn
  let R := (2:ℝ)^finrank ℚ K
  have oneR : 1 ≤ R := one_le_pow₀ (by norm_num)
  refine ⟨C*R,mul_pos cp (zero_lt_one.trans_le oneR),?_⟩
  intro F H D a b x z B cubic unit ker sub orig dest off diff nv factor radical J
  have nax : a ⬝ᵥ x ≠ 0 := fun eq ↦ off (ker ▸ (show x ∈ LinearMap.ker (dotProductEquiv K _ a) from eq))
  have ad : a ⬝ᵥ (z-x) = 0 := show z-x ∈ LinearMap.ker (dotProductEquiv K _ a) from ker ▸ (sub diff)
  have identity := rankZero_polarDifference F (z-x) a b x factor ad (radical _ diff)
  rw [add_sub_cancel,orig.2,dest.2,sub_zero] at identity
  have hit : x ∈ J := (mul_eq_zero.mp identity.symm).resolve_left nax
  have inJ : D ≤ J := radical
  have hitZ : z ∈ J := by simpa only [sub_add_cancel] using J.add_mem (inJ diff) hit
  have nb : b ≠ 0 := fun zero ↦ nv (by change polar F (z-x) = 0; simp [factor,zero,linForm])
  have dim : finrank K J + 1 = n := by
    have rank := (dotProductEquiv K _ b).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr nb)
    simpa [J] using rank
  refine ⟨dim,inJ,fun h ↦ off (h hit),hit,hitZ,?_⟩
  have van (y : Vec K n) (hy : y ∈ J) : eval y (polar F (z-x)) = 0 := by
    have byz : b ⬝ᵥ y = 0 := hy
    rw [factor,map_mul,show eval y (linForm b) = b ⬝ᵥ y by simp [linForm,dotProduct],byz,mul_zero]
  have box := integralDifference_mem (zero_le_one.trans unit) dest.1 orig.1
  exact (height F J (z-x) (R*B) cubic dim van nv (one_le_mul_of_one_le_of_one_le oneR unit) box).trans_eq (by ring)

/-- Any polynomial of the specified degree and height that is proper and
invariant on the second hyperplane trace gives a uniform bound for its
actual open quotient images. -/
theorem rankZero_secondEquation_images (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n d : ℕ) (hn : 0 < n)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n))
      (a b x z : Vec K n) (P : Poly K n) (B : ℝ), F.IsHomogeneous 3 → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → D ≤ E → finrank K D = 2 → relMinimum D 1 * relMinimum D 2 ≤ A*B →
      LinearMap.ker (dotProductEquiv K _ a) = H → x ∈ zeroBox F B → z ∈ zeroBox F B →
      x ∉ H → z-x ∈ D → z-x ∉ vertex F → polar F (z-x) = linForm a * linForm b →
      (∀ v ∈ D, b ⬝ᵥ v = 0) →
      let J := LinearMap.ker (dotProductEquiv K _ b)
      P.IsHomogeneous d → coeffHeight P ≤ A*B^A → (∃ v ∈ J ⊓ H, eval v P ≠ 0) →
      (∀ v ∈ J ⊓ H, ∀ w ∈ D, eval (v+w) P = eval v P) →
      CardBound (D.mkQ '' {v | v ∈ J ∧ v ∉ H ∧ v ∈ zeroBox P B})
        (C * planeHeight D * B^((n:ℝ)-4+η)) := by
  let R := (2:ℝ)^finrank ℚ K
  have oneR : 1 ≤ R := one_le_pow₀ (by norm_num)
  obtain ⟨L,hL,minima⟩ := lattice K n
  obtain ⟨V,pV,second⟩ := rankZero_actualDifference_hyperplane K n hn
  obtain ⟨U,pU,first⟩ := invariantSection_hyperplaneHeight K n hn
  let M := max (A+1) (max (max (V*A) (U*R*A)) (L*A))
  have high : A+1 ≤ M := le_max_left ..
  have vM : V*A ≤ M := (le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..))
  have uM : U*R*A ≤ M := (le_max_right ..).trans ((le_max_left ..).trans (le_max_right ..))
  have lM : L*A ≤ M := (le_max_right ..).trans (le_max_right ..)
  have oneM : 1 ≤ M := by linarith
  obtain ⟨c,images⟩ := flag K n d M η oneM hη
  refine ⟨max 1 c,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro F H E D a b x z P B cubic hB coeff inv sub rankD prod ker orig dest out diff nv factor radical J homogeneous pHeight proper constant
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  obtain ⟨rankJ,inJ,transverse,_,_,jHeight⟩ := second F H D a b x z B cubic unit ker (sub.trans inv.2.1)
    orig dest out diff nv factor radical
  have hHeight := first F H E (z-x) (R*B) cubic inv (sub diff) nv
    (one_le_mul_of_one_le_of_one_le oneR unit) (integralDifference_mem bp.le dest.1 orig.1)
  have dHeight := (minima D).1
  rw [rankD] at dHeight
  simp [Fin.prod_univ_succ] at dHeight
  have absorb (T v : ℝ) (pos : 0 ≤ v) (small : v*A ≤ M) (bound : T ≤ v*coeffHeight F*B) :
      T ≤ M*B^M := calc
    T ≤ v*(A*B^A)*B := bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coeff pos) bp.le)
    _ = (v*A)*B^(A+1) := by rw [Real.rpow_add_one bp.ne']; ring
    _ ≤ _ := mul_le_mul small (Real.rpow_le_rpow_of_exponent_le unit high)
      (Real.rpow_nonneg bp.le _) (zero_le_one.trans oneM)
  have j := absorb _ V pV.le vM jHeight
  have h := absorb _ (U*R) (mul_nonneg pU.le (zero_le_one.trans oneR)) uM (hHeight.trans_eq (by ring))
  have d : planeHeight D ≤ M*B^M := calc
    _ ≤ L*(A*B) := dHeight.trans (mul_le_mul_of_nonneg_left prod (zero_le_one.trans hL))
    _ = (L*A)*B := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul lM (by simpa using (Real.rpow_le_rpow_of_exponent_le unit oneM)) bp.le
      (zero_le_one.trans oneM)
  have f := pHeight.trans (mul_le_mul (show A ≤ M by linarith)
    (Real.rpow_le_rpow_of_exponent_le unit (by linarith : A ≤ M)) (Real.rpow_nonneg bp.le _)
    (zero_le_one.trans oneM))
  have counted := images J H D P B hB (le_inf inJ (sub.trans inv.2.1)) inv.1 transverse j h d homogeneous f proper constant
  have rJ : (finrank K J : ℝ)+1 = n := by exact_mod_cast rankJ
  have exp : (finrank K J : ℝ)-finrank K D-1+η = n-4+η := by rw [rankD]; push_cast; linarith
  rw [exp] at counted
  exact counted.weaken (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
    (Height.mulHeight_pos _).le) (Real.rpow_nonneg bp.le _))

/-- The second use of DIVFLAG for a genuine rank-zero difference u.
When F is nonzero on J∩H, the number of actual quotient images in its
second hyperplane is O(J_D B^(n-4+η)). The second-plane constant is
uniform in the difference and in both defining hyperplanes. -/
theorem rankZero_regularHyperplane_images (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0 < n)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n))
      (a b x z : Vec K n) (B : ℝ), F.IsHomogeneous 3 → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → D ≤ E → finrank K D = 2 → relMinimum D 1 * relMinimum D 2 ≤ A*B →
      LinearMap.ker (dotProductEquiv K _ a) = H → x ∈ zeroBox F B → z ∈ zeroBox F B →
      x ∉ H → z-x ∈ D → z-x ∉ vertex F → polar F (z-x) = linForm a * linForm b →
      (∀ v ∈ D, b ⬝ᵥ v = 0) →
      let J := LinearMap.ker (dotProductEquiv K _ b)
      (∃ v ∈ J ⊓ H, eval v F ≠ 0) →
      CardBound (D.mkQ '' {v | v ∈ J ∧ v ∉ H ∧ v ∈ zeroBox F B})
        (C * planeHeight D * B^((n:ℝ)-4+η)) := by
  obtain ⟨C,hC,count⟩ := rankZero_secondEquation_images lattice flag K n 3 hn A η hA hη
  refine ⟨C,hC,?_⟩
  intro F H E D a b x z B cubic hB coeff inv sub rankD prod ker orig dest out diff nv factor radical J proper
  exact count F H E D a b x z F B cubic hB coeff inv sub rankD prod ker orig dest out diff nv factor
    radical cubic coeff proper (fun v hv w hw ↦ inv.2.2 v hv.2 w (sub hw))

end DimensionGrowth
