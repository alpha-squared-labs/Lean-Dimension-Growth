/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums

/-! The moving-pencil count in eight effective variables at the translated centre `T = 0`. Coordinates are
`(c₁,c₂,c₀,p₁,p₂,w,d₁,d₂)` for a shift and in the same order for a frequency.
The six prescribed frequencies leave the two frequencies dual to `p` free.
The exceptional ratio imposes one further equation after adjoining `U`. -/

@[expose] public noncomputable section
open MvPolynomial Finset
namespace DimensionGrowth.MovingEightZeroCentre
variable {k : Type} [Field k]

/-- The three output coefficients, the coefficient of `X`, and both coefficients
of `Z` before multiplication by `U`. The two `p`-frequency slots are free. -/
def weights (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) : Fin 8 → Poly k 8 :=
  let t : Fin 2 → Fin 8 := ![3,4]
  let dx (i : Fin 2) := 2 * ∑ j : Fin 2,
    (X 3*C (P.M₀ i j) + X 4*C (P.M₁ i j)) * X ((![6,7] : Fin 2 → Fin 8) j)
  ![X 3*X 5 + rename t (b 0), X 4*X 5 + rename t (b 1), rename t H, 0, 0,
    X 0*X 3 + X 1*X 4, dx 0 + rename t (P.b 0), dx 1 + rename t (P.b 1)]

/-- Fill in the stationary frequencies at the fixed scalar `U`. -/
def frequency {R : Type*} [CommRing R] (a : Fin 8 → R) (U s t : R) : Fin 8 → R :=
  ![-U*a 0,-U*a 1,-U*a 2,s,t,-U*a 5,-U*a 6,-U*a 7]

/-- In the eight adapted coordinates the large row requires the six stationary
frequencies and the flat ratio equation on the original shift and frequency. -/
def exceptional (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) :
    Set (Vec k 16) := {z | let h : Vec k 8 := front (n:=8) z; let l : Vec k 8 := back (m:=8) z
      ∃ U : k, l = frequency (fun i ↦ eval h (weights P b H i)) U (l 3) (l 4) ∧
        2*U*eval h F + dot l h = 0}

/-- The last output equation fixes `U` on the endpoint open. -/
theorem uniqueScalar (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (h l : Vec k 8)
    (openH : eval ![h 3,h 4] H ≠ 0) {U V : k}
    (hu : l 2 = -U*eval h (weights P b H 2)) (hv : l 2 = -V*eval h (weights P b H 2)) : U = V := by
  have atH : eval h (weights P b H 2) = eval ![h 3,h 4] H := by
    simp [weights,eval_rename,show h ∘ (![3,4] : Fin 2 → Fin 8) = ![h 3,h 4] by funext i; fin_cases i <;> rfl]
  exact neg_injective (mul_right_cancel₀ (atH ▸ openH) (hu.symm.trans hv))

/-- The exceptional locus lies in the polynomial image of a proper hypersurface
in eleven variables `(h,U,ℓ₁,ℓ₂)`. Its dimension is at most ten in the original
sixteen shift-frequency coordinates. -/
theorem exceptional_codim [Infinite k] (F : Poly k 8) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) : codimAtLeast (exceptional F P b H) 6 := by
  let inc : Fin 8 → Fin 11 := Fin.castAdd 3
  let L : Fin 8 → Poly k 11 := frequency (fun i ↦ rename inc (weights P b H i)) (X 8) (X 9) (X 10)
  let out : Fin 16 → Poly k 11 := Fin.append (fun i ↦ X (inc i)) L
  let D : Poly k 11 := 2*X 8*rename inc F + ∑ i : Fin 8, L i * X (inc i)
  have u8 (h : Vec k 8) (U s t : k) : Fin.append h ![U,s,t] 8 = U := Fin.append_right h ![U,s,t] (0 : Fin 3)
  have s9 (h : Vec k 8) (U s t : k) : Fin.append h ![U,s,t] 9 = s := Fin.append_right h ![U,s,t] (1 : Fin 3)
  have t10 (h : Vec k 8) (U s t : k) : Fin.append h ![U,s,t] 10 = t := Fin.append_right h ![U,s,t] (2 : Fin 3)
  have evalL (h : Vec k 8) (U s t : k) (i : Fin 8) :
      eval (Fin.append h ![U,s,t]) (L i) = frequency (fun i ↦ eval h (weights P b H i)) U s t i := by
    have first : (Fin.append h ![U,s,t]) ∘ inc = h := by funext i; exact Fin.append_left ..
    fin_cases i <;> simp [L,frequency,eval_rename,first,u8,s9,t10]
  have evalD (h : Vec k 8) (U s t : k) : eval (Fin.append h ![U,s,t]) D =
      2*U*eval h F + dot (frequency (fun i ↦ eval h (weights P b H i)) U s t) h := by
    have first : (Fin.append h ![U,s,t]) ∘ inc = h := by funext i; exact Fin.append_left ..
    simp [D,eval_rename,first,evalL,dot,inc,u8]
  have proper : D ≠ 0 := by
    intro e
    let h : Vec k 8 := Pi.single 3 1
    have test := evalD h 0 1 0
    rw [e,map_zero] at test
    simp [h,dot,frequency,Pi.single_apply] at test
  let S := {x : Vec k 11 | eval x D = 0}
  have subset : exceptional F P b H ⊆ parametrizedImage (a:=0) S out := by
    intro z hz
    let h : Vec k 8 := front (n:=8) z
    let l : Vec k 8 := back (m:=8) z
    change ∃ U, l = _ ∧ _ at hz
    obtain ⟨U,eqn,flat⟩ := hz
    let y : Vec k 11 := Fin.append h ![U,l 3,l 4]
    have cut : y ∈ S := (evalD h U (l 3) (l 4)).trans (eqn ▸ flat)
    refine ⟨y,cut,0,?_⟩
    have noTail : Fin.append y (0 : Vec k 0) = y := by funext i; exact Fin.append_left y 0 i
    rw [noTail]
    funext i
    cases i using Fin.addCases (m:=8) (n:=8) with
    | left i => simp [out,y,inc,h,front]
    | right i =>
      change eval y (out (i.natAdd 8)) = l i
      rw [show out (i.natAdd 8) = L i from Fin.append_right ..,evalL]
      exact congrFun eqn.symm i
  have image := parametrizedImage_dimension (a:=0) S out
  rw [Nat.cast_zero,add_zero] at image
  exact Or.inr ⟨by decide,(affineDim_mono subset).trans (image.trans
    (affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=10) proper)))⟩

variable [Fintype k]
open scoped Classical

def punctured (ψ : AddChar k ℂ) (A a b : k) : ℂ :=
  ∑ x : k, if x ≠ a ∧ x ≠ b then ψ (A*x) else 0

private theorem punctured_le (ψ : AddChar k ℂ) (A a b : k) : ‖punctured ψ A a b‖ ≤ residueSize k := by
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _x : k, (1:ℝ) := sum_le_sum fun x _ ↦ by split_ifs <;> simp [AddChar.norm_apply]
    _ = _ := by simp [residueSize]

private theorem punctured_nonzero (ψ : AddChar k ℂ) (nt : ψ ≠ 1) {A : k} (active : A ≠ 0) (a b : k) :
    ‖punctured ψ A a b‖ ≤ 2 := by
  classical
  have orth : ∑ x : k, ψ (A*x) = 0 := by
    simpa [mul_comm A,active] using AddChar.sum_mulShift (R':=ℂ) A (AddChar.IsPrimitive.of_ne_one nt)
  let cut : Finset k := {a,b}
  have split : punctured ψ A a b + ∑ x ∈ cut, ψ (A*x) = 0 := by
    rw [←orth,punctured,←Finset.sum_filter]
    convert Finset.sum_sdiff (s₁:=cut) (s₂:=univ) (Finset.subset_univ cut) (f:=fun x ↦ ψ (A*x)) using 1
    simp [cut,Finset.sdiff_eq_filter,not_or]
  rw [eq_neg_of_add_eq_zero_left split,norm_neg]
  exact (norm_sum_le ..).trans ((by simpa [AddChar.norm_apply] using
    (show (({a,b} : Finset k).card : ℝ) ≤ 2 by exact_mod_cast (Finset.card_le_two (a:=a) (b:=b)))) :
      ∑ x ∈ cut, ‖ψ (A*x)‖ ≤ 2)

/-- The two endpoint masks in the `X` coordinate remain in the sum. -/
def ratioCoordinate (ψ : AddChar k ℂ) (w A R : k) : ℂ :=
  ∑ r : k, if r ≠ 0 ∧ r ≠ 1 then
    ∑ x : k, if x ≠ r*w ∧ x ≠ (r-1)*w then ψ (A*x-R*r) else 0 else 0

/-- Translating `X` by `ρw` separates the ratio and the open coordinate. -/
theorem ratioCoordinate_eq (ψ : AddChar k ℂ) (w A R : k) :
    ratioCoordinate ψ w A R = punctured ψ (A*w-R) 0 1 * punctured ψ A 0 (-w) := by
  classical
  unfold ratioCoordinate punctured
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro r _
  by_cases hr : r ≠ 0 ∧ r ≠ 1
  · rw [ite_eq_left hr,ite_eq_left hr,mul_sum,←Equiv.sum_comp (Equiv.addRight (r*w))
      (fun x : k ↦ if x ≠ r*w ∧ x ≠ (r-1)*w then ψ (A*x-R*r) else 0)]
    apply sum_congr rfl
    intro x _
    change (if x+r*w ≠ r*w ∧ x+r*w ≠ (r-1)*w then ψ (A*(x+r*w)-R*r) else 0) =
      ψ ((A*w-R)*r) * (if x ≠ 0 ∧ x ≠ -w then ψ (A*x) else 0)
    have eq₂ : x+r*w = (r-1)*w ↔ x = -w := by constructor <;> intro h <;> linear_combination h
    have iff : (x+r*w ≠ r*w ∧ x+r*w ≠ (r-1)*w) ↔ (x ≠ 0 ∧ x ≠ -w) :=
      and_congr (by simp) (not_congr eq₂)
    by_cases hx : x ≠ 0 ∧ x ≠ -w
    · rw [ite_eq_left (iff.mpr hx),ite_eq_left hx,←AddChar.map_add_eq_mul]
      congr 1; ring
    · rw [ite_eq_right (fun h ↦ hx (iff.mp h)),ite_eq_right hx,mul_zero]
  · simp [hr]

/-- The zero-centre term after the three output sums. `W` is evaluated at the
original shift, `A` is the remaining `X` coefficient, and `Cₓ` the two `Z`
coefficients. The multiplier is `q` in the eight effective coordinates. -/
def contribution (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (h l : Vec k 8) (U : k) : ℂ :=
  let W i := eval h (weights P b H i)
  let Cx : Vec k 2 := ![l 6 + U*W 6,l 7 + U*W 7]
  if l 0 = -U*W 0 ∧ l 1 = -U*W 1 ∧ l 2 = -U*W 2 then
    (Fintype.card k : ℂ)*ψ (U*eval h F)*(∑ z : Vec k 2, ψ (dot Cx z))*
      ratioCoordinate ψ (h 5) (l 5+U*W 5) (2*U*eval h F + dot l h) else 0

/-- The generic and exceptional rows of the zero-centre term, with no restriction
on the characteristic beyond nontriviality of the additive character. -/
theorem contribution_rows (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (F : Poly k 8) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (h l : Vec k 8) (U : k) :
    ‖contribution ψ F P b H h l U‖ ≤ residueSize k^5 ∧
    (Fin.append h l ∉ exceptional F P b H → ‖contribution ψ F P b H h l U‖ ≤ 2*residueSize k^4) := by
  classical
  let W i := eval h (weights P b H i)
  let A := l 5 + U*W 5
  let Cx : Vec k 2 := ![l 6+U*W 6,l 7+U*W 7]
  let R := 2*U*eval h F + dot l h
  let q := residueSize k
  have pos : 0 ≤ q := by exact Nat.cast_nonneg _
  by_cases output : l 0 = -U*W 0 ∧ l 1 = -U*W 1 ∧ l 2 = -U*W 2
  swap
  · have gone : contribution ψ F P b H h l U = 0 := by unfold contribution; exact ite_eq_right output
    simp [gone,residueSize]
  have val : contribution ψ F P b H h l U = (Fintype.card k:ℂ)*ψ (U*eval h F)*
      (if Cx=0 then (Fintype.card k:ℂ)^2 else 0) * (punctured ψ (A*h 5-R) 0 1 * punctured ψ A 0 (-h 5)) := by
    unfold contribution
    rw [ite_eq_left output,sum_char_dot ψ nt,ratioCoordinate_eq]
  by_cases cx : Cx = 0
  swap
  · simp [val,cx,residueSize]
  have normEq : ‖contribution ψ F P b H h l U‖ = q^3 * (‖punctured ψ (A*h 5-R) 0 1‖ * ‖punctured ψ A 0 (-h 5)‖) := by
    simp only [val,ite_eq_left cx,norm_mul,AddChar.norm_apply,mul_one,norm_pow,Complex.norm_natCast,q,residueSize]; ring
  rw [normEq]
  have bounded (a x y : k) := punctured_le ψ a x y
  constructor
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul (bounded ..) (bounded ..) (norm_nonneg _) pos)
      (pow_nonneg pos 3)).trans_eq (by ring)
  intro outside
  have active : A ≠ 0 ∨ R ≠ 0 := by
    by_contra! dead
    apply outside
    have fh : front (n:=8) (Fin.append h l) = h := funext (Fin.append_left h l)
    have fl : back (m:=8) (Fin.append h l) = l := funext (Fin.append_right h l)
    simp only [exceptional,Set.mem_ofPred_eq,fh,fl]
    change ∃ u, l = frequency W u (l 3) (l 4) ∧ _
    refine ⟨U,?_,dead.2⟩
    have c₁ := congrFun cx 0
    have c₂ := congrFun cx 1
    change l 6 + U*W 6 = 0 at c₁
    change l 7 + U*W 7 = 0 at c₂
    funext i
    fin_cases i
    · exact output.1
    · exact output.2.1
    · exact output.2.2
    · rfl
    · rfl
    · change l 5 = -U*W 5
      have ax : l 5+U*W 5=0 := dead.1
      linear_combination ax
    · change l 6 = -U*W 6
      linear_combination c₁
    · change l 7 = -U*W 7
      linear_combination c₂
  have localBound : ‖punctured ψ (A*h 5-R) 0 1‖ * ‖punctured ψ A 0 (-h 5)‖ ≤ q*2 := by
    by_cases nz : A ≠ 0
    · exact mul_le_mul (bounded ..) (punctured_nonzero ψ nt nz ..) (norm_nonneg _) pos
    have nzr : A*h 5-R ≠ 0 := by simpa [not_ne_iff.mp nz] using active.resolve_left nz
    simpa [mul_comm q] using mul_le_mul (punctured_nonzero ψ nt nzr 0 1) (bounded A 0 (-h 5)) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  exact (mul_le_mul_of_nonneg_left localBound (pow_nonneg pos 3)).trans_eq (by ring)

end DimensionGrowth.MovingEightZeroCentre
