/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightFreeRayTransform
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import Mathlib.Tactic

/-! At a rank-two member the inverse matrix furnishes both preimages.
The two low coefficients are original-frequency polynomials in the scalar
of degrees at most one and two. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingEightFreeRay
open MovingEightSingularDirection MovingEightPair
open MovingEightZeroCentre (weights)
variable {k : Type} [Field k]

def xFrequency (l : Vec k 8) : Vec k 2 := ![l 6,l 7]

/-- Joint large-row tests obtained at scalar zero. -/
def flatTests (J : Mat k 2) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (l : Vec k 8) : Prop :=
  (l 3-l 5*eval ![1,0] (b 0)-dot (pencilTwist P) (J *ᵥ xFrequency l)/2 = 0) ∧
    (-l 5*l 0-quad J (xFrequency l)/4=0)

theorem coefficients_zero (J : Mat k 2) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (h l : Vec k 8) :
    (coefficients J F P b H h l 0 1=0 ∧ coefficients J F P b H h l 0 2=0) ↔ flatTests J P b l := by
  have eq : linearTwist P b H h l 0=xFrequency l := by funext i; fin_cases i <;> simp [linearTwist,xFrequency]
  change ((_ - _ - dot _ (J *ᵥ linearTwist P b H h l 0)/2=0) ∧
      (-_*parallel P b H h l 0-quad J (linearTwist P b H h l 0)/4=0)) ↔ _
  simp [eq,parallel,flatTests]

theorem phasePolynomials [NeZero (2:k)] (J : Mat k 2) (sym : J.IsSymm) (F : Poly k 8) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (h l : Vec k 8) :
    ∃ A D : Polynomial k, A.natDegree ≤ 1 ∧ D.natDegree ≤ 2 ∧ ∀ u,
      A.eval u=coefficients J F P b H h l u 1 ∧ D.eval u=coefficients J F P b H h l u 2 := by
  let W i := eval h (weights P b H i)
  let L := xFrequency l
  let V : Vec k 2 := ![W 6,W 7]
  let B := pencilTwist P
  let bq := eval ![1,0] (b 0)
  let f₃ := eval h (pderiv 3 F)
  let f₅ := eval h (pderiv 5 F)
  let a₀ := l 3-l 5*bq-dot B (J *ᵥ L)/2
  let a₁ := f₃-f₅*bq-dot B (J *ᵥ V)/2
  let d₀ := -(l 5)*l 0-quad J L/4
  let d₁ := -f₅*l 0-l 5*W 0-dot V (J *ᵥ L)/2
  let d₂ := -f₅*W 0-quad J V/4
  let A : Polynomial k := .C a₀+.C a₁*.X
  let D : Polynomial k := .C d₀+.C d₁*.X+.C d₂*.X^2
  refine ⟨A,D,by dsimp [A]; compute_degree,by dsimp [D]; compute_degree,?_⟩
  intro u
  have form : linearTwist P b H h l u=u • V+L := by
    funext i; fin_cases i <;> simp [linearTwist,V,L,W,xFrequency,add_comm]
  have pr : parallel P b H h l u=l 0+u*W 0 := rfl
  change _ = (l 3+u*f₃)-(l 5+u*f₅)*bq-dot B (J *ᵥ linearTwist P b H h l u)/2 ∧
    _ = -(l 5+u*f₅)*parallel P b H h l u-quad J (linearTwist P b H h l u)/4
  rw [form,Pencil.quad_expand J sym V L u,pr,mulVec_add,mulVec_smul]
  change _ = _-B ⬝ᵥ (u • (J *ᵥ V)+J *ᵥ L)/2 ∧ _
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
  simp only [A,D,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
  dsimp only [a₀,a₁,d₀,d₁,d₂,dot,dotProduct]
  constructor <;> (try rw [show (4:k)=2*2 by ring]) <;> field_simp [NeZero.ne (2:k)] <;> ring

variable [Fintype k]

/-- At most two exceptional original scalars unless the two actual
frequency equations already hold at scalar zero. -/
theorem exceptionalScalars_card [NeZero (2:k)] (J : Mat k 2) (sym : J.IsSymm) (F : Poly k 8) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (h l : Vec k 8) (out : ¬ flatTests J P b l) :
    (univ.filter fun u : k ↦ coefficients J F P b H h l u 1=0 ∧ coefficients J F P b H h l u 2=0).card ≤ 2 := by
  obtain ⟨A,D,hA,hD,ev⟩ := phasePolynomials J sym F P b H h l
  let Y := univ.filter fun u : k ↦ coefficients J F P b H h l u 1=0 ∧ coefficients J F P b H h l u 2=0
  have count (f : Polynomial k) (nf : f ≠ 0) (deg : f.natDegree≤2) (root : ∀ u∈Y, f.eval u=0) : Y.card ≤ 2 := by
    apply (card_le_card (t:=f.roots.toFinset) ?_).trans ((Multiset.toFinset_card_le _).trans (f.card_roots'.trans deg))
    intro u hu
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nf).mpr (root u hu))
  by_cases na : A=0
  · have nd : D ≠ 0 := by
      intro zero
      exact out ((coefficients_zero J F P b H h l).mp ⟨by simpa [na] using (ev 0).1.symm,
        by simpa [zero] using (ev 0).2.symm⟩)
    exact count D nd hD fun u hu ↦ ((ev u).2).trans (mem_filter.mp hu).2.2
  · exact count A na (by omega) fun u hu ↦ ((ev u).1).trans (mem_filter.mp hu).2.1

omit [Fintype k] in
private theorem lift (P : Pencil k 2) (nd : P.M₀.det ≠ 0) (v : Vec k 2) :
    P.M₀ *ᵥ (P.M₀⁻¹ *ᵥ v)=v := by rw [mulVec_mulVec,P.M₀.mul_nonsing_inv (isUnit_iff_ne_zero.mpr nd),one_mulVec]

omit [Fintype k] in
private theorem rank_two (P : Pencil k 2) (nd : P.M₀.det ≠ 0) : P.M₀.rank=2 := by
  simpa using P.M₀.rank_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nd))

private theorem scalarSum_triv (ψ : AddChar k ℂ) (J : Mat k 2) (F : Poly k 8) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (h l : Vec k 8) (u : k) :
    ‖scalarSum ψ J F P b H h l u‖ ≤ residueSize k^2 := by
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ : k, ∑ _ : k, (1:ℝ) := sum_le_sum fun r _ ↦ (norm_sum_le ..).trans (sum_le_sum fun s _ ↦ by
      split_ifs
      · rw [norm_mul,AddChar.norm_apply,mul_one,norm_pow]
        apply pow_le_one₀ (norm_nonneg _)
        rcases quadraticChar_isQuadratic k (u/(r*(1-r))*s) with e|e|e <;> rw [e] <;> norm_num
      · simp)
    _ = _ := by simp [residueSize,pow_two]

/-- The original fixed-U rank-two piece costs at most q⁴. Outside the
two scalar tests the bound is q³(14+3√q). -/
theorem fixed_rankTwo (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (F : Poly k 8) (P : Pencil k 2) (nd : P.M₀.det ≠ 0) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hH : H.IsHomogeneous 2) (h l : Vec k 8) (u : k) (free : ray false P b H=0) :
    ‖fixed ψ false F P b H h l u‖ ≤ residueSize k^4 ∧
      (¬(coefficients P.M₀⁻¹ F P b H h l u 1=0 ∧ coefficients P.M₀⁻¹ F P b H h l u 2=0) →
        ‖fixed ψ false F P b H h l u‖ ≤ residueSize k^3*(14+3*Real.sqrt (residueSize k))) := by
  by_cases hu : u=0 ∨ project false l+u • displacement false P b H h≠0
  · rw [fixed_off ψ false F P b H h l u free hu,norm_zero]
    constructor <;> intros <;> unfold residueSize <;> positivity
  push Not at hu
  have fac := fixed_eq ψ nt odd false P.M₀⁻¹ P.sym₀.inv F P b H h l u hu.1 free hu.2 (lift P nd _) (lift P nd _)
  have rg := rank_two P nd
  have one : (2:ℝ)-(P.M₀.rank:ℝ)/2=1 := by rw [rg]; norm_num
  constructor
  · rw [fac,norm_mul,norm_mul,norm_mul,Complex.norm_natCast,AddChar.norm_apply,one_mul,gauss_norm ψ nt odd,one,Real.rpow_one]
    have bound := mul_le_mul_of_nonneg_left (scalarSum_triv ψ P.M₀⁻¹ F P b H h l u)
      (show 0≤residueSize k*residueSize k by unfold residueSize; positivity)
    exact bound.trans_eq (by ring)
  · intro bad
    have act : ∃ i, coefficients P.M₀⁻¹ F P b H h l u i ≠ 0 := by by_contra! all; exact bad ⟨all 1,all 2⟩
    have cap := fixed_bound ψ nt odd false P.M₀⁻¹ P.sym₀.inv F P b H hH h l u hu.1 free hu.2 (lift P nd _)
      (lift P nd _) (Or.inl act)
    rw [one,Real.rpow_one] at cap
    exact cap.trans_eq (by ring)

/-- Sum over all original scalars. If the constant terms of the linear
and reciprocal coefficients fail the two joint tests, at most two scalars
cost q⁴ and all others save a square root. -/
theorem rankTwo_rows [NeZero (2:k)] [NeZero (3:k)] {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (P : Pencil k 2) (nd : P.M₀.det ≠ 0) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i,(b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (model : ∀ a y, eval (Fin.append a y) F=dot a (output b H y)+remainder P y)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (free : ray false P b H=0) (h l : Vec k 8) :
    ‖raySlicedSum ψ F P b H h l‖ ≤ residueSize k^5 ∧
      (¬flatTests P.M₀⁻¹ P b l → ‖raySlicedSum ψ F P b H h l‖ ≤ residueSize k^4*(16+3*Real.sqrt (residueSize k))) := by
  rw [ray_eq_sum hom P b H hb hH model ψ nt odd false (by simp)]
  let q := residueSize k
  let high := q^4
  let low := q^3*(14+3*Real.sqrt q)
  have qp : 0≤q := Nat.cast_nonneg _
  have each (u : k) := fixed_rankTwo ψ nt odd F P nd b H hH h l u free
  constructor
  · exact (norm_sum_le ..).trans ((sum_le_sum fun u _ ↦ (each u).1).trans_eq (by simp [residueSize]; ring))
  · intro out
    let cut (u : k) := coefficients P.M₀⁻¹ F P b H h l u 1=0 ∧ coefficients P.M₀⁻¹ F P b H h l u 2=0
    have card : ((univ.filter cut).card:ℝ) ≤ 2 := by exact_mod_cast exceptionalScalars_card P.M₀⁻¹ P.sym₀.inv F P b H h l out
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ u : k, ((if cut u then high else 0)+low) := sum_le_sum fun u _ ↦ by
        by_cases yes : cut u
        · rw [ite_eq_left yes]; exact (each u).1.trans (le_add_of_nonneg_right (by dsimp [low]; positivity))
        · rw [ite_eq_right yes,zero_add]; exact (each u).2 yes
      _ = ((univ.filter cut).card:ℝ)*high+q*low := by rw [sum_add_distrib,←sum_filter]; simp [q,residueSize]
      _ ≤ 2*high+q*low := by gcongr
      _ = _ := by dsimp [high,low,q]; ring

end DimensionGrowth.MovingEightFreeRay
