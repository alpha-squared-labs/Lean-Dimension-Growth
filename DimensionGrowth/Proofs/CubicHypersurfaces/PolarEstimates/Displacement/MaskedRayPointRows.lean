/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRaySingleScale
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayExceptional
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayRowBudget

/-! The four pointwise choices on an original deleted ray, with the full common radical retained in the actual quadratic block. -/
public noncomputable section
open Module Matrix MvPolynomial Finset Submodule
open scoped Classical
open DimensionGrowth.Pencil
namespace DimensionGrowth.MaskedRay
variable {k : Type} [Field k] [Fintype k] {m E : ℕ}

theorem deletedOneRay_odd [NeZero (2:k)] [NeZero (3:k)] (M : EndpointOpen k) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (P : Pencil k m) (divisor : rayDivisor M E)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (γ : Point k 2) (sing : γ∈deletedDirections M) (parity : Odd (P.matrix γ.rep).rank) (h w : Vec k (m+2)) :
    let Q := residueSize k
    let G := Q^((m:ℝ)-(P.matrix γ.rep).rank/2)
    ‖deletedOneRay ψ F M γ h w‖≤G*((2*E+6:ℕ)+3*Real.sqrt Q) := by
  intro Q G
  let A := G*((2*E+6:ℕ)+3*Real.sqrt Q)
  have qp : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have nn : 0≤A := mul_nonneg (Real.rpow_nonneg qp.le _) (by positivity)
  by_cases same : γ.rep 0*(back (m:=m) (n:=2) h) 1-γ.rep 1*(back (m:=m) (n:=2) h) 0=0
  · exact (deletedOneRay_parallel_zero ψ F M γ sing h w same) ▸ norm_zero.trans_le nn
  rw [deletedOneRay_eq_fixed ψ F hom M γ h w,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (sq_nonneg _)).trans
  have each (u : k) : ‖(if u=0 then 0 else fixedDeletedRay ψ F M γ.rep h w u)‖≤Q*A := by
    by_cases zero : u=0
    · simpa [zero] using mul_nonneg qp.le nn
    · rw [ite_eq_right zero];exact fixedDeletedRay_odd M ψ nt odd F P divisor model γ.rep h w same parity zero
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ ↦ each u) (sq_nonneg _)).trans_eq
  simp only [sum_const,card_univ,nsmul_eq_mul]
  change Q⁻¹^2*(Q*(Q*A))=A
  field_simp

theorem deletedOneRay_pointRow [NeZero (2:k)] [NeZero (3:k)]
    (M : EndpointOpen k) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (F : Poly k (m+2)) (hom : F.IsHomogeneous 3)
    (P : Pencil k m) (divisor : rayDivisor M E) (model : ∀ x t,eval (Fin.append x t) F=
      quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (γ : Point k 2) (sing : γ∈deletedDirections M) (b : Vec k m)
    (liftB : radicalRestriction (P.matrix γ.rep) (fun i ↦ eval γ.rep (P.b i))=0 →
      (P.matrix γ.rep) *ᵥ b=fun i ↦ eval γ.rep (P.b i))
    (U S T : Set (Vec (Alg k) ((m+2)+(m+2))))
    (single : ∀ (h w : Vec k (m+2)) (u : k), front (n:=2) w+u • front (n:=2) (gradientAt F h)∈rayFrequencySpace P γ.rep →
      geomGrid U (Fin.append h w))
    (free : ∀ (cut : Bool) (h w : Vec k (m+2)),
      γ.rep 0*(back (m:=m) (n:=2) h) 1-γ.rep 1*(back (m:=m) (n:=2) h) 0≠0 →
      front (n:=2) (gradientAt F h)∈rayFrequencySpace P γ.rep →
      w∈freeRayFrequencySpace (rayFrequencySpace P γ.rep) γ.rep b cut → geomGrid (if cut then T else S) (Fin.append h w))
    (z : Vec k ((m+2)+(m+2))) :
    let A := P.matrix γ.rep
    let twist := decide (radicalRestriction A (fun i ↦ eval γ.rep (P.b i))≠0)
    let row := singularRow m A.rank (finrank k (rayFrequencySpace P γ.rep)) twist
    let V : Fin 4 → Set (Vec (Alg k) ((m+2)+(m+2))) := ![Set.univ,U,S,T]
    ∃ i, geomGrid (V i) z ∧
      ‖(if front z=0 then 0 else deletedOneRay ψ F M γ (front z) (back z))‖≤(2*E+11)*residueSize k^(row i).1 := by
  intro A twist row V
  let q := γ.rep
  let W := rayFrequencySpace P q
  let B := radicalRestriction A (fun i ↦ eval q (P.b i))
  let h := front (m:=m+2) (n:=m+2) z
  let w := back (m:=m+2) (n:=m+2) z
  let D := front (n:=2) (gradientAt F h)
  let v := front (n:=2) w
  let Z := deletedOneRay ψ F M γ h w
  let Q := residueSize k
  let e := (m:ℝ)-(A.rank:ℝ)/2
  let C := 2*(E:ℝ)+11
  let G := Q^e
  have q1 : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ); exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have nG := Real.rpow_nonneg (show 0≤Q by linarith) e
  obtain ⟨short,shortOdd,active,plain,saved,crude⟩ := singularRow_powerBounds E Q e q1
  push_cast at short shortOdd active plain saved crude
  have dead : ‖(0:ℂ)‖≤C*Q^(row 0).1 := by change ‖(0:ℂ)‖≤C*Q^((0:ℝ)); simp [C]; positivity
  by_cases hd : h=0
  · exact ⟨0,Set.mem_univ _,by simpa only [show front z=h from rfl,hd,ite_true] using dead⟩
  simp only [show front z=h from rfl,hd,ite_false]
  change ∃ i,geomGrid (V i) z ∧ ‖Z‖≤C*Q^(row i).1
  by_cases empty : Z=0
  · exact ⟨0,Set.mem_univ _,empty ▸ dead⟩
  have apart : q 0*(back (m:=m) (n:=2) h) 1-q 1*(back (m:=m) (n:=2) h) 0≠0 :=
    fun par ↦ empty (deletedOneRay_parallel_zero ψ F M γ sing h w par)
  obtain ⟨u,hit⟩ : ∃ u : k,fixedDeletedRay ψ F M q h w u≠0 := by
    by_contra! none
    apply empty
    rw [show Z=_ from deletedOneRay_eq_fixed ψ F hom M γ h w]
    change ∀ u : k,fixedDeletedRay ψ F M γ.rep h w u=0 at none
    simp [none]
  have mem : v+u • D∈W := fixedDeletedRay_frequency M ψ nt odd F P model q h w u hit
  have pair : Fin.append h w=z := Fin.append_castAdd_natAdd
  have rad : twist=decide (B≠0) := rfl
  by_cases grad : D∈W
  · have vx : v∈W := by simpa using W.sub_mem mem (W.smul_mem u grad)
    have base : geomGrid (V 2) z := by
      rw [←pair]; exact free false h w apart grad ((mem_freeRayFrequencySpace W q b false w).mpr ⟨vx,by simp⟩)
    by_cases zero : B=0
    · have ht : twist=false := by simp [rad,zero]
      by_cases rankOdd : Odd A.rank
      · refine ⟨2,base,?_⟩
        have bound := deletedOneRay_odd M ψ nt odd F hom P divisor model γ sing rankOdd h w
        have rise : ((2*E+6:ℕ):ℝ)+3*Real.sqrt Q≤((2*E+8:ℕ):ℝ)+3*Real.sqrt Q := by push_cast; linarith
        exact bound.trans ((mul_le_mul_of_nonneg_left rise nG).trans (by simpa [row,ht,singularRow] using saved))
      have bq := liftB zero
      by_cases line : dot (back (m:=m) (n:=2) w) q-dot b v/2=0
      · refine ⟨3,?_,?_⟩
        · rw [←pair]; exact free true h w apart grad ((mem_freeRayFrequencySpace W q b true w).mpr ⟨vx,fun _ ↦ line⟩)
        · exact (deletedOneRay_countBounds M ψ nt odd F hom P model γ h w).1.trans
            (by simpa [row,ht,singularRow,rankOdd] using crude)
      · have space : W=A.mulVecLin.range := sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr ⟨b,bq⟩)
        rw [space] at grad vx
        obtain ⟨d,gd⟩ := grad
        obtain ⟨y,vy⟩ := vx
        have bound := fixedDeletedRay_exceptional M ψ nt odd F P divisor model q h w apart b y d bq vy gd (Or.inl line)
        rw [←deletedOneRay_eq_fixed ψ F hom M γ h w] at bound
        exact ⟨2,base,bound.trans (by simpa [row,ht,singularRow] using saved)⟩
    · have ht : twist=true := by simp [rad,zero]
      exact ⟨2,base,((deletedOneRay_countBounds M ψ nt odd F hom P model γ h w).2 zero).trans
        (by simpa [row,ht,singularRow] using active)⟩
  · refine ⟨1,pair ▸ single h w u mem,?_⟩
    have fixed := deletedOneRay_singleBound M ψ nt odd F hom P model γ h w grad
    by_cases zero : B=0
    · have ht : twist=false := by simp [rad,zero]
      by_cases parity : Odd A.rank
      · exact (deletedOneRay_singleOdd M ψ nt odd F hom P divisor model γ h w apart parity grad).trans
          (by simpa [row,ht,singularRow,parity] using shortOdd)
      · exact fixed.1.trans (by simpa [row,ht,singularRow,parity] using plain)
    · have ht : twist=true := by simp [rad,zero]
      exact (fixed.2 zero).trans (by simpa [row,ht,singularRow] using short)

end DimensionGrowth.MaskedRay
