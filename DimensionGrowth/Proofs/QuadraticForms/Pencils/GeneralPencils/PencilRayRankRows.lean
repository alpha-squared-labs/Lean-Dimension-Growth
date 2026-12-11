/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayUniformBounds
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables

/-! Three ranges of member ranks in the count for large regular binary pencils satisfy the fifth-scale
inequality on the entire original displacement and frequency space. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

/-- Sufficient rank thresholds for a codimension-zero row. -/
def rayRankRange (P : Pencil k m) (q : Vec k 2) : Prop :=
  let r := (P.matrix q).rank
  m+12≤3*r ∨ (m+6≤3*r ∧ radicalRestriction (P.matrix q) (fun i ↦ eval q (P.b i))≠0) ∨
    (m+9≤3*r ∧ Odd r)

private theorem wholeRow (hm : 7≤m) (f : Vec k ((m+2)+(m+2)) → ℂ) (β C : ℝ)
    (budget : 6*β≤5*(m:ℝ)-6) (bound : ∀ z, ‖f z‖≤C*residueSize k^β) :
    fitsFifth f C ((m+2)+(m+2)) := by
  let N := (m+2)+(m+2)
  let whole : Chart (Alg k) N := ⟨[],[]⟩
  have cap : complexity (Set.univ : Set (Vec (Alg k) N)) N :=
    ⟨le_rfl,[whole],by simp [N]; omega,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
  refine ⟨[(β,0)],by simp; omega,?_,fun _ ↦ Set.univ,?_,?_⟩
  · intro a ha
    obtain rfl : a=(β,0) := by simpa using ha
    push_cast
    linarith
  · intro a ha
    obtain rfl : a=(β,0) := by simpa using ha
    exact ⟨cap,Or.inr ⟨Nat.zero_le _,by simp [affineDim_univ]⟩⟩
  · intro z; exact ⟨(β,0),by simp,Set.mem_univ _,bound z⟩

/-- An actual row of the two-scalar transform, uniform in the character,
pencil, field and individual rational root. -/
theorem singularRay_rankRows [NeZero (2:k)] [NeZero (3:k)] (hm : 7≤m)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (F : Poly k (m+2))
    (hom : F.IsHomogeneous 3) (P : Pencil k m) (reg : P.regular)
    (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (γ : Point k 2) (sing : γ∈singularRays P) (range : rayRankRange P γ.rep) :
    fitsFifth (n:=m+2) (fun z ↦ if front z=0 then 0 else rayPiece ψ F P γ.rep (front z) (back z))
      (2*m+9) ((m+2)+(m+2)) := by
  let Q := residueSize k
  let r := (P.matrix γ.rep).rank
  let e := (m:ℝ)-(r:ℝ)/2
  let C := (2*(m:ℝ)+9)
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have q1 : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ); exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have sq := Real.one_le_sqrt.mpr q1
  have nG := Real.rpow_nonneg pos.le e
  have mc : 0≤(m:ℝ) := Nat.cast_nonneg _
  have finish (β : ℝ) (budget : 6*β≤5*(m:ℝ)-6) (bound : ∀ h w, ‖rayPiece ψ F P γ.rep h w‖≤C*Q^β) :
      fitsFifth (n:=m+2) (fun z ↦ if front z=0 then 0 else rayPiece ψ F P γ.rep (front z) (back z)) C ((m+2)+(m+2)) := by
    apply wholeRow hm _ _ _ budget
    intro z
    split_ifs
    · rw [norm_zero]
      exact mul_nonneg (by dsimp [C]; positivity) (Real.rpow_nonneg pos.le _)
    · exact bound _ _
  have est (h w : Vec k (m+2)) := rayPiece_countBounds ψ nt odd F hom P model γ.rep γ.rep_ne_zero h w
  rcases range with hi | ⟨hi,nb⟩ | ⟨hi,parity⟩
  · have hr : (m:ℝ)+12≤3*(r:ℝ) := by exact_mod_cast hi
    apply finish (e+1) (by dsimp [e]; linarith)
    intro h w
    apply (est h w).1.trans
    rw [Real.rpow_add pos,Real.rpow_one]
    change Q*Q^e≤C*(Q^e*Q)
    rw [mul_comm Q]
    exact le_mul_of_one_le_left (mul_nonneg nG pos.le) (by dsimp [C]; linarith)
  · have hr : (m:ℝ)+6≤3*(r:ℝ) := by exact_mod_cast hi
    apply finish e (by dsimp [e]; linarith)
    intro h w
    exact ((est h w).2 nb).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) nG)
  · have hr : (m:ℝ)+9≤3*(r:ℝ) := by exact_mod_cast hi
    apply finish (e+1/2) (by dsimp [e]; linarith)
    intro h w
    apply (rayPiece_oddBound ψ nt odd F hom P reg model γ sing parity h w).trans
    change Q^e*((2*m+6:ℕ)+3*Real.sqrt Q)≤C*Q^(e+1/2)
    rw [Real.rpow_add pos,←Real.sqrt_eq_rpow]
    have coeff : ((2*m+6:ℕ):ℝ)+3*Real.sqrt Q≤C*Real.sqrt Q := by
      dsimp only [C]; push_cast
      nlinarith [mul_nonneg mc (sub_nonneg.mpr sq)]
    exact (mul_le_mul_of_nonneg_left coeff nG).trans_eq (by ring)

/-- Residual single-root rows after applying all codimension-zero rank estimates. -/
def LowRankSingularRayRows : Prop := by
  classical
  exact ∀ m ≥ 7, ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (P : Pencil k m) (F : Poly k (m+2)) (ψ : AddChar k ℂ),
    ψ ≠ 1 → geoForm 3 F → P.regular →
    (∀ x : Vec (Alg k) 2, x ≠ 0 → 3 ≤ (x 0 • P.M₀.map (algebraMap k (Alg k)) +
      x 1 • P.M₁.map (algebraMap k (Alg k))).rank) →
    (∀ x, eval x F = quad (P.matrix (back x)) (front x) +
      dot (fun i ↦ eval (back x) (P.b i)) (front x) + eval (back x) P.C) →
    ∀ γ ∈ singularRays P, ¬rayRankRange P γ.rep → fitsFifth (n:=m+2) (fun z ↦
      if front z=0 then 0 else rayPiece ψ F P γ.rep (front z) (back z)) C b

theorem pencilRows_of_lowRankSingularRays (lower : LowRankSingularRayRows) : Claim.pencilRows := by
  apply pencilRows_of_singularRayRows
  intro m hm
  obtain ⟨C,b,p₀,rest⟩ := lower m hm
  refine ⟨max C (2*m+9),max b ((m+2)+(m+2)),max 3 p₀,?_⟩
  intro k _ _ char P F ψ nt geo reg minimum model γ sing
  by_cases inside : rayRankRange P γ.rep
  · have large : 3<ringChar k := (le_max_left ..).trans_lt char
    have nz (s : ℕ) (pos : 0<s) (small : s≤3) : (s:k)≠0 := fun z ↦
      (small.trans_lt large).not_ge (Nat.le_of_dvd pos ((ringChar.spec k s).mp z))
    let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
    let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
    have split (a : Vec k m) (t : Vec k 2) := model (Fin.append a t)
    have head (a : Vec k m) (t : Vec k 2) : front (m:=m) (n:=2) (Fin.append a t)=a := funext fun _ ↦ Fin.append_left ..
    have tail (a : Vec k m) (t : Vec k 2) : back (m:=m) (n:=2) (Fin.append a t)=t := funext fun _ ↦ Fin.append_right ..
    simp only [head,tail] at split
    exact ((singularRay_rankRows hm ψ nt (by omega) F geo.1 P reg split γ sing inside).monoConstant
      (le_max_right ..)).enlarge (le_max_right ..)
  · exact ((rest k ((le_max_right ..).trans_lt char) P F ψ nt geo reg minimum model γ sing inside).monoConstant
      (le_max_left ..)).enlarge (le_max_left ..)

end DimensionGrowth.Pencil
