/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayScaleMask
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayCount
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayUniformBounds

/-! The punctured ratio-scale transform with the regular quotient pencil endpoint tests. The
Gaussian completion in the count for large regular binary pencils is unchanged on a fixed tangent
member, and the ratio exclusion is supplied by the degree-bounded radical divisor. -/
public noncomputable section
open Module Matrix MvPolynomial Finset Submodule
open scoped Classical
open DimensionGrowth.Pencil
namespace DimensionGrowth.MaskedRay
variable {k : Type} [Field k] [Fintype k] {m E : ℕ}

theorem fixedDeletedRay_curve (M : EndpointOpen k) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (F : Poly k (m+2)) (P : Pencil k m)
    (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k (m+2)) {U : k} (nu : U≠0) (b y : Vec k m)
    (bq : (P.matrix q) *ᵥ b=fun i ↦ eval q (P.b i)) (vy : (P.matrix q) *ᵥ y=front (n:=2) (w+U • gradientAt F h)) :
    let A := P.matrix q
    let f := w+U • gradientAt F h
    let c := eval q P.C-quad A b/4
    let a := dot (back (m:=m) f) q-dot b (front (n:=2) f)/2
    let d := -quad A y/4
    let κ := 2*U*eval h F+dot w h
    fixedDeletedRay ψ F M q h w U = (ψ (U*eval h F)*rayGauss ψ P q)*
      movingEightScalePairSum ψ U c a d κ (fun s ↦ (quadraticChar k s:ℂ)^A.rank)
        (fun r t ↦ rayEnds M (back (m:=m) h) r (t • q)) := by
  intro A f c a d κ
  simp only [fixedDeletedRay,movingEightScalePairSum,mul_sum]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro t _
  split_ifs with keep
  · let σ := U/(r*(1-r))
    have ns : σ*t≠0 := mul_ne_zero (div_ne_zero nu (mul_ne_zero keep.1 (sub_ne_zero.mpr keep.2.1.symm))) keep.2.2.1
    rw [rayTangent_freeScale ψ nt odd P model q ns _ _ b y bq vy]
    let phase := σ*t^3*c+t*a-quad A y/(4*(σ*t))
    have same : U*(1-2*r)*eval h F-r*dot w h+phase=U*eval h F+(σ*c*t^3+a*t+d/(σ*t)-κ*r) := by
      simp only [phase,d,κ,div_eq_mul_inv,_root_.mul_inv_rev]; ring
    change ψ _*(ψ phase*((quadraticChar k (σ*t):ℂ)^A.rank*rayGauss ψ P q))= _
    calc
      _ = ψ (U*(1-2*r)*eval h F-r*dot w h+phase)*((quadraticChar k (σ*t):ℂ)^A.rank*rayGauss ψ P q) := by
        rw [AddChar.map_add_eq_mul]; ring
      _ = _ := by rw [same,AddChar.map_add_eq_mul]; ring
  · simp

/-- Square-root saving in the complete masked ratio-scale sum. The
power of q includes all original tangent coordinates, even at rank three
or four; U has been fixed and the common q⁻² has not yet been applied. -/
theorem fixedDeletedRay_curveBound_of_ratioCap (M : EndpointOpen k) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (F : Poly k (m+2)) (P : Pencil k m)
    (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k (m+2)) (cap : ∀ (u s : k),u≠0 → s≠0 →
      (movingScaleExcluded u (fun r t ↦ rayEnds M (back (m:=m) h) r (t • q)) s).card≤2*E+6) {U : k} (nu : U≠0) (b y : Vec k m)
    (bq : (P.matrix q) *ᵥ b=fun i ↦ eval q (P.b i)) (vy : (P.matrix q) *ᵥ y=front (n:=2) (w+U • gradientAt F h)) :
    let A := P.matrix q
    let f := w+U • gradientAt F h
    (eval q P.C-quad A b/4≠0 ∨ dot (back (m:=m) f) q-dot b (front (n:=2) f)/2≠0 ∨
      2*U*eval h F+dot w h≠0 ∨ -quad A y/4≠0 ∨ Odd A.rank) →
    ‖fixedDeletedRay ψ F M q h w U‖≤residueSize k^((m:ℝ)-(A.rank:ℝ)/2)*(residueSize k*((2*E+6:ℕ)+3*Real.sqrt (residueSize k))) := by
  intro A f active
  let c := eval q P.C-quad A b/4
  let a := dot (back (m:=m) f) q-dot b (front (n:=2) f)/2
  let d := -quad A y/4
  have G := (quadratic_rank_radical ψ nt odd A ((P.sym₀.smul _).add (P.sym₁.smul _)) 0).1 (fun _ _ ↦ by simp [dot])
  have normG : ‖rayGauss ψ P q‖=residueSize k^((m:ℝ)-(A.rank:ℝ)/2) := by
    simpa [A,rayGauss,phaseSum,dot] using G
  rw [fixedDeletedRay_curve M ψ nt odd F P model q h w nu b y bq vy,norm_mul,norm_mul,AddChar.norm_apply,one_mul,normG]
  exact mul_le_mul_of_nonneg_left ((movingEight_scaleRatioRows ψ nt odd U c a d _ nu (P.matrix q).rank _ (2*E+6)
    (fun s ns ↦ cap U s nu ns)).1 active)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)


theorem fixedDeletedRay_curveBound (M : EndpointOpen k) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (F : Poly k (m+2)) (P : Pencil k m)
    (divisor : rayDivisor M E) (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k (m+2)) (apart : q 0*(back (m:=m) (n:=2) h) 1-q 1*(back (m:=m) (n:=2) h) 0≠0) {U : k} (nu : U≠0) (b y : Vec k m)
    (bq : (P.matrix q) *ᵥ b=fun i ↦ eval q (P.b i)) (vy : (P.matrix q) *ᵥ y=front (n:=2) (w+U • gradientAt F h)) :
    let A := P.matrix q
    let f := w+U • gradientAt F h
    (eval q P.C-quad A b/4≠0 ∨ dot (back (m:=m) f) q-dot b (front (n:=2) f)/2≠0 ∨
      2*U*eval h F+dot w h≠0 ∨ -quad A y/4≠0 ∨ Odd A.rank) →
    ‖fixedDeletedRay ψ F M q h w U‖≤residueSize k^((m:ℝ)-(A.rank:ℝ)/2)*(residueSize k*((2*E+6:ℕ)+3*Real.sqrt (residueSize k))) :=
  fixedDeletedRay_curveBound_of_ratioCap M ψ nt odd F P model q h w
    (fun u s zu zs ↦ rayScaleExcluded M divisor q (back (m:=m) h) apart u s zu zs) nu b y bq vy

theorem fixedDeletedRay_odd_of_ratioCap (M : EndpointOpen k) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k (m+2)) (P : Pencil k m) (model : ∀ x u,eval (Fin.append x u) F=
      quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k (m+2)) (cap : ∀ (u s : k),u≠0 → s≠0 →
      (movingScaleExcluded u (fun r t ↦ rayEnds M (back (m:=m) h) r (t • q)) s).card≤2*E+6)
    (parity : Odd (P.matrix q).rank) {u : k} (nu : u≠0) :
    let Q := residueSize k
    let G := Q^((m:ℝ)-(P.matrix q).rank/2)
    ‖fixedDeletedRay ψ F M q h w u‖≤Q*(G*((2*E+6:ℕ)+3*Real.sqrt Q)) := by
  intro Q G
  let A := P.matrix q
  let bq := fun i ↦ eval q (P.b i)
  have nQ : 0≤Q := Nat.cast_nonneg _
  have nG : 0≤G := Real.rpow_nonneg nQ _
  have B : (2:ℝ)≤(2*E+6:ℕ)+3*Real.sqrt Q := by push_cast; linarith [Real.sqrt_nonneg Q,Nat.cast_nonneg (α:=ℝ) E]
  by_cases zero : radicalRestriction A bq=0
  · have sym : A.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
    obtain ⟨b,hb⟩ := (radicalRestriction_zero_iff A sym bq).mp zero
    let v := front (n:=2) (w+u • gradientAt F h)
    by_cases can : radicalRestriction A v=0
    · obtain ⟨y,hy⟩ := (radicalRestriction_zero_iff A sym v).mp can
      have est := fixedDeletedRay_curveBound_of_ratioCap M ψ nt odd F P model q h w cap nu b y hb hy
        (Or.inr (Or.inr (Or.inr (Or.inr parity))))
      exact est.trans_eq (by dsimp only [G,Q,A]; ring)
    · have gone : fixedDeletedRay ψ F M q h w u=0 := by
        unfold fixedDeletedRay
        apply sum_eq_zero; intro r _
        apply sum_eq_zero; intro t _
        split_ifs
        · apply mul_eq_zero_of_right
          by_contra live
          have compat := rayTangent_compatible ψ nt odd P model q (u/(r*(1-r))) t v _ live
          change _ • radicalRestriction A bq+radicalRestriction A v=0 at compat
          simp only [zero,smul_zero,zero_add] at compat
          exact can compat
        · rfl
      rw [gone,norm_zero]
      exact mul_nonneg nQ (mul_nonneg nG (by linarith))
  · apply ((fixedDeletedRay_count M ψ nt odd F P model q h w nu).2 zero).trans
    apply mul_le_mul_of_nonneg_left _ nQ
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left B nG

theorem fixedDeletedRay_odd (M : EndpointOpen k) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k (m+2)) (P : Pencil k m) (divisor : rayDivisor M E) (model : ∀ x u,eval (Fin.append x u) F=
      quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k (m+2)) (apart : q 0*(back (m:=m) (n:=2) h) 1-q 1*(back (m:=m) (n:=2) h) 0≠0)
    (parity : Odd (P.matrix q).rank) {u : k} (nu : u≠0) :
    let Q := residueSize k
    let G := Q^((m:ℝ)-(P.matrix q).rank/2)
    ‖fixedDeletedRay ψ F M q h w u‖≤Q*(G*((2*E+6:ℕ)+3*Real.sqrt Q)) :=
  fixedDeletedRay_odd_of_ratioCap M ψ nt odd F P model q h w
    (fun u s zu zs ↦ rayScaleExcluded M divisor q (back (m:=m) h) apart u s zu zs) parity nu

end DimensionGrowth.MaskedRay
