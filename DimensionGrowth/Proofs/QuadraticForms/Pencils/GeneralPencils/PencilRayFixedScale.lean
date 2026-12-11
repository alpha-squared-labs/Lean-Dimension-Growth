/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayTangentSum
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScaleRatio

/-! The fixed-U sum on an actual nonzero normal ray of the count for large regular binary pencils. Both
translated determinant masks and the phase of the scalar ratio are retained. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

/-- The unnormalized contribution at a fixed scale parameter U after the
cubic barycentre translation. The integration variables are the original
ratio, the scale of the centre on the ray, and all tangent coordinates. -/
def fixedRaySum (ψ : AddChar k ℂ) (F : Poly k (m+2)) (P : Pencil k m) (q : Vec k 2) (h w : Vec k (m+2)) (U : k) : ℂ :=
  let f := w+U • gradientAt F h
  let p := back (m:=m) h
  ∑ r : k, ∑ t : k, if r≠0 ∧ r≠1 ∧ t≠0 ∧ rayEndpointPair P p r (t • q) then
    ψ (U*(1-2*r)*eval h F-r*dot w h)*rayTangentSum ψ F q (U/(r*(1-r))) t (front (n:=2) f) (back (m:=m) f) else 0

theorem fixedRay_freeScale (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (F : Poly k (m+2)) (P : Pencil k m)
    (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k (m+2)) {U : k} (nu : U≠0) (b y : Vec k m)
    (bq : (P.matrix q) *ᵥ b=fun i ↦ eval q (P.b i)) (vy : (P.matrix q) *ᵥ y=front (n:=2) (w+U • gradientAt F h)) :
    let A := P.matrix q
    let f := w+U • gradientAt F h
    let c := eval q P.C-quad A b/4
    let a := dot (back (m:=m) f) q-dot b (front (n:=2) f)/2
    let d := -quad A y/4
    let κ := 2*U*eval h F+dot w h
    fixedRaySum ψ F P q h w U = (ψ (U*eval h F)*rayGauss ψ P q)*
      movingEightScalePairSum ψ U c a d κ (fun s ↦ (quadraticChar k s:ℂ)^A.rank)
        (fun r t ↦ rayEndpointPair P (back (m:=m) h) r (t • q)) := by
  intro A f c a d κ
  simp only [fixedRaySum,movingEightScalePairSum,mul_sum]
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
theorem fixedRay_freeScale_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (F : Poly k (m+2)) (P : Pencil k m)
    (reg : P.regular) (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k (m+2)) (apart : q 0*(back (m:=m) (n:=2) h) 1-q 1*(back (m:=m) (n:=2) h) 0≠0) {U : k} (nu : U≠0) (b y : Vec k m)
    (bq : (P.matrix q) *ᵥ b=fun i ↦ eval q (P.b i)) (vy : (P.matrix q) *ᵥ y=front (n:=2) (w+U • gradientAt F h)) :
    let A := P.matrix q
    let f := w+U • gradientAt F h
    (eval q P.C-quad A b/4≠0 ∨ dot (back (m:=m) f) q-dot b (front (n:=2) f)/2≠0 ∨
      2*U*eval h F+dot w h≠0 ∨ -quad A y/4≠0 ∨ Odd A.rank) →
    ‖fixedRaySum ψ F P q h w U‖≤residueSize k^((m:ℝ)-(A.rank:ℝ)/2)*(residueSize k*((2*m+6:ℕ)+3*Real.sqrt (residueSize k))) := by
  intro A f active
  have G := (quadratic_rank_radical ψ nt odd A ((P.sym₀.smul _).add (P.sym₁.smul _)) 0).1 (fun _ _ ↦ by simp [dot])
  have normG : ‖rayGauss ψ P q‖=residueSize k^((m:ℝ)-(A.rank:ℝ)/2) := by
    simpa [A,rayGauss,phaseSum,dot] using G
  rw [fixedRay_freeScale ψ nt odd F P model q h w nu b y bq vy,norm_mul,norm_mul,AddChar.norm_apply,one_mul,normG]
  exact mul_le_mul_of_nonneg_left ((singularRay_scaleRows ψ nt odd P reg q (back (m:=m) h) apart _ _ _ _ _ nu).1 active)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end DimensionGrowth.Pencil
