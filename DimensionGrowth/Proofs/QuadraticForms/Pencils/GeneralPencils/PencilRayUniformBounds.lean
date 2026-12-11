/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayCompatibleScales
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointCrossRank

/-! Uniform bounds before imposing any positive-codimension support equations.
The normalization is that of the original two-scalar transform. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

private theorem normalizedRay_bound [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ)
    (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (P : Pencil k m) (q : Vec k 2)
    (nq : q≠0) (h w : Vec k (m+2)) {C : ℝ} (nn : 0≤C)
    (bound : ∀ u≠0, ‖fixedRaySum ψ F P q h w u‖≤residueSize k*C) :
    ‖rayPiece ψ F P q h w‖≤C := by
  let Q := residueSize k
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  rw [rayPiece_eq_fixed ψ F hom P q nq h w,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (sq_nonneg _)).trans
  have each (u : k) : ‖(if u=0 then 0 else fixedRaySum ψ F P q h w u)‖≤Q*C := by
    by_cases hz : u=0
    · simpa [hz] using mul_nonneg pos.le nn
    · simpa [hz] using bound u hz
  have total := sum_le_sum (s:=univ) fun u _ ↦ each u
  apply (mul_le_mul_of_nonneg_left total (sq_nonneg _)).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul]
  change Q⁻¹^2*(Q*(Q*C))=C
  field_simp

/-- On the full parameter space the normalized ray costs at most qG, or 2G
when the quadratic coefficient is nonzero on the radical. -/
theorem rayPiece_countBounds [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (P : Pencil k m)
    (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (nq : q≠0) (h w : Vec k (m+2)) :
    let Q := residueSize k
    let G := Q^((m:ℝ)-(P.matrix q).rank/2)
    ‖rayPiece ψ F P q h w‖≤Q*G ∧ (radicalRestriction (P.matrix q) (fun i ↦ eval q (P.b i))≠0 →
      ‖rayPiece ψ F P q h w‖≤2*G) := by
  intro Q G
  have nQ : 0≤Q := Nat.cast_nonneg _
  have nG : 0≤G := Real.rpow_nonneg nQ _
  have per (u : k) (nu : u≠0) := fixedRay_countBound ψ nt odd F P model q h w nu
  exact ⟨normalizedRay_bound ψ F hom P q nq h w (mul_nonneg nQ nG) (fun u nu ↦ (per u nu).1),
    fun nb ↦ normalizedRay_bound ψ F hom P q nq h w (by positivity) (fun u nu ↦ (per u nu).2 nb)⟩

omit [Fintype k] in
theorem radicalRestriction_zero_iff (A : Mat k m) (sym : A.IsSymm) (v : Vec k m) :
    radicalRestriction A v=0 ↔ v∈A.mulVecLin.range := by
  change _ ↔ ∃ x, A *ᵥ x=v
  rw [←endpointQuadratic_compatibility_iff A sym]
  constructor
  · intro zero x hx
    exact LinearMap.congr_fun zero ⟨x,hx⟩
  · intro vanish
    ext x
    exact vanish x.val x.property

/-- A fixed nonzero scalar has square-root saving at odd tangent rank
on transverse displacements, including frequencies with no radical lift. -/
theorem fixedRay_oddBound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k (m+2)) (P : Pencil k m) (reg : P.regular) (model : ∀ x u,eval (Fin.append x u) F=
      quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k (m+2)) (apart : q 0*(back (m:=m) (n:=2) h) 1-q 1*(back (m:=m) (n:=2) h) 0≠0)
    (parity : Odd (P.matrix q).rank) {u : k} (nu : u≠0) :
    let Q := residueSize k
    let G := Q^((m:ℝ)-(P.matrix q).rank/2)
    ‖fixedRaySum ψ F P q h w u‖≤Q*(G*((2*m+6:ℕ)+3*Real.sqrt Q)) := by
  intro Q G
  let A := P.matrix q
  let bq := fun i ↦ eval q (P.b i)
  have nQ : 0≤Q := Nat.cast_nonneg _
  have nG : 0≤G := Real.rpow_nonneg nQ _
  have B : (2:ℝ)≤(2*m+6:ℕ)+3*Real.sqrt Q := by push_cast; linarith [Real.sqrt_nonneg Q,Nat.cast_nonneg (α:=ℝ) m]
  by_cases zero : radicalRestriction A bq=0
  · have sym : A.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
    obtain ⟨b,hb⟩ := (radicalRestriction_zero_iff A sym bq).mp zero
    let v := front (n:=2) (w+u • gradientAt F h)
    by_cases can : radicalRestriction A v=0
    · obtain ⟨y,hy⟩ := (radicalRestriction_zero_iff A sym v).mp can
      have est := fixedRay_freeScale_bound ψ nt odd F P reg model q h w apart nu b y hb hy
        (Or.inr (Or.inr (Or.inr (Or.inr parity))))
      exact est.trans_eq (by dsimp only [G,Q,A]; ring)
    · have gone : fixedRaySum ψ F P q h w u=0 := by
        unfold fixedRaySum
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
  · apply ((fixedRay_countBound ψ nt odd F P model q h w nu).2 zero).trans
    apply mul_le_mul_of_nonneg_left _ nQ
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left B nG

/-- At odd rank the ratio-scale estimate saves a square root even when the
cubic, linear and reciprocal phase coefficients all vanish. -/
theorem rayPiece_oddBound [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (P : Pencil k m)
    (reg : P.regular) (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (γ : Point k 2) (sing : γ∈singularRays P) (parity : Odd (P.matrix γ.rep).rank) (h w : Vec k (m+2)) :
    let Q := residueSize k
    let G := Q^((m:ℝ)-(P.matrix γ.rep).rank/2)
    ‖rayPiece ψ F P γ.rep h w‖≤G*((2*m+6:ℕ)+3*Real.sqrt Q) := by
  intro Q G
  have nG : 0≤G := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have nn : 0≤G*((2*m+6:ℕ)+3*Real.sqrt Q) := by positivity
  by_cases apart : γ.rep 0*(back (m:=m) (n:=2) h) 1-γ.rep 1*(back (m:=m) (n:=2) h) 0=0
  · simpa only [singularRay_parallel_zero ψ F P γ sing h w apart,norm_zero] using nn
  exact normalizedRay_bound ψ F hom P γ.rep γ.rep_ne_zero h w nn
    fun _ nu ↦ fixedRay_oddBound ψ nt odd F P reg model γ.rep h w apart parity nu

end DimensionGrowth.Pencil
