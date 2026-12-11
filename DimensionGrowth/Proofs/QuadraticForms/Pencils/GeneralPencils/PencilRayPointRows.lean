/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayRowBudget

/-! Select one of the four support rows on the original finite-field grid. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial Finset Submodule
open scoped Classical
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

theorem singularRay_pointRow [NeZero (2:k)] [NeZero (3:k)]
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (F : Poly k (m+2)) (hom : F.IsHomogeneous 3)
    (P : Pencil k m) (reg : P.regular) (model : ∀ x t,eval (Fin.append x t) F=
      quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (γ : Point k 2) (sing : γ∈singularRays P) (b : Vec k m)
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
      ‖(if front z=0 then 0 else rayPiece ψ F P γ.rep (front z) (back z))‖≤(2*m+11)*residueSize k^(row i).1 := by
  intro A twist row V
  let q := γ.rep
  let W := rayFrequencySpace P q
  let B := radicalRestriction A (fun i ↦ eval q (P.b i))
  let h := front (m:=m+2) (n:=m+2) z
  let w := back (m:=m+2) (n:=m+2) z
  let D := front (n:=2) (gradientAt F h)
  let v := front (n:=2) w
  let Z := rayPiece ψ F P q h w
  let Q := residueSize k
  let e := (m:ℝ)-(A.rank:ℝ)/2
  let C := 2*(m:ℝ)+11
  let G := Q^e
  have q1 : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ); exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have nG := Real.rpow_nonneg (show 0≤Q by linarith) e
  obtain ⟨short,shortOdd,active,plain,saved,crude⟩ := singularRow_powerBounds m Q e q1
  have dead : ‖(0:ℂ)‖≤C*Q^(row 0).1 := by change ‖(0:ℂ)‖≤C*Q^((0:ℝ)); simp [C]; positivity
  by_cases hd : h=0
  · exact ⟨0,Set.mem_univ _,by simpa only [show front z=h from rfl,hd,ite_true] using dead⟩
  simp only [show front z=h from rfl,hd,ite_false]
  change ∃ i,geomGrid (V i) z ∧ ‖Z‖≤C*Q^(row i).1
  by_cases empty : Z=0
  · exact ⟨0,Set.mem_univ _,empty ▸ dead⟩
  have apart : q 0*(back (m:=m) (n:=2) h) 1-q 1*(back (m:=m) (n:=2) h) 0≠0 :=
    fun par ↦ empty (singularRay_parallel_zero ψ F P γ sing h w par)
  obtain ⟨u,hit⟩ : ∃ u : k,fixedRaySum ψ F P q h w u≠0 := by
    by_contra! none
    apply empty
    rw [show Z=_ from rayPiece_eq_fixed ψ F hom P q γ.rep_ne_zero h w]
    simp [none]
  have mem : v+u • D∈W := fixedRay_mem_frequencySpace ψ nt odd F P model q h w u hit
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
        have bound := rayPiece_oddBound ψ nt odd F hom P reg model γ sing rankOdd h w
        have rise : ((2*m+6:ℕ):ℝ)+3*Real.sqrt Q≤((2*m+8:ℕ):ℝ)+3*Real.sqrt Q := by push_cast; linarith
        exact bound.trans ((mul_le_mul_of_nonneg_left rise nG).trans (by simpa [row,ht,singularRow] using saved))
      have bq := liftB zero
      by_cases line : dot (back (m:=m) (n:=2) w) q-dot b v/2=0
      · refine ⟨3,?_,?_⟩
        · rw [←pair]; exact free true h w apart grad ((mem_freeRayFrequencySpace W q b true w).mpr ⟨vx,fun _ ↦ line⟩)
        · exact (rayPiece_countBounds ψ nt odd F hom P model q γ.rep_ne_zero h w).1.trans
            (by simpa [row,ht,singularRow,rankOdd] using crude)
      · have space : W=A.mulVecLin.range := sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr ⟨b,bq⟩)
        rw [space] at grad vx
        obtain ⟨d,gd⟩ := grad
        obtain ⟨y,vy⟩ := vx
        have bound := freeRay_exceptionalBound ψ nt odd F P reg model q h w apart b y d bq vy gd (Or.inl line)
        rw [←rayPiece_eq_fixed ψ F hom P q γ.rep_ne_zero h w] at bound
        exact ⟨2,base,bound.trans (by simpa [row,ht,singularRow] using saved)⟩
    · have ht : twist=true := by simp [rad,zero]
      exact ⟨2,base,((rayPiece_countBounds ψ nt odd F hom P model q γ.rep_ne_zero h w).2 zero).trans
        (by simpa [row,ht,singularRow] using active)⟩
  · refine ⟨1,pair ▸ single h w u mem,?_⟩
    have fixed := rayPiece_oneScalar ψ nt odd F hom P model q γ.rep_ne_zero h w grad
    by_cases zero : B=0
    · have ht : twist=false := by simp [rad,zero]
      by_cases parity : Odd A.rank
      · exact (rayPiece_oneScalar_oddBound ψ nt odd F hom P reg model q γ.rep_ne_zero h w apart parity grad).trans
          (by simpa [row,ht,singularRow,parity] using shortOdd)
      · exact fixed.1.trans (by simpa [row,ht,singularRow,parity] using plain)
    · have ht : twist=true := by simp [rad,zero]
      exact (fixed.2 zero).trans (by simpa [row,ht,singularRow] using short)

end DimensionGrowth.Pencil
