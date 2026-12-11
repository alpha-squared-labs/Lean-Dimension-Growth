/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRegularOppositeRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentreRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables

/-! The remaining singular-centre estimate for the regular pencil has nonzero
normal barycentre, both original endpoint masks and the original frequency. -/
public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.Pencil

private theorem singularCentre_split {k : Type} [Field k] [Fintype k] {m : ℕ} [NeZero m]
    (ψ : AddChar k ℂ) (P : Pencil k m) (F : Poly k (m+2)) (h w : Vec k (m+2)) :
    let S := {x : Vec k (m+2) | (P.matrix (back x)).det≠0}
    let t := fun (x : Vec k (m+2)) (b r : k) ↦ back (m:=m) (n:=2) (x+(r/(b+r)) • h)
    scalarPiece ψ F S (fun _ x b r ↦ b*r*(b+r)≠0 ∧ (P.matrix (t x b r)).det=0) h w=
      ZeroCentre.zeroPiece ψ F P h w+
      scalarPiece ψ F S (fun _ x b r ↦ b*r*(b+r)≠0 ∧ t x b r≠0 ∧ (P.matrix (t x b r)).det=0) h w := by
  intro S t
  unfold ZeroCentre.zeroPiece scalarPiece phaseSum
  rw [←mul_add]
  apply congrArg (_ * ·)
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases zero : t x b r=0
  · have det : (P.matrix (0:Vec k 2)).det=0 := by simp [matrix]
    change back (m:=m) (n:=2) (x+(r/(b+r)) • h)=0 at zero
    simp only [Set.mem_ofPred_eq,det,and_true,zero,t,ne_self_iff_false,and_false,ite_false,add_zero]
    rfl
  · change back (m:=m) (n:=2) (x+(r/(b+r)) • h)≠0 at zero
    simp [t,zero]

/-- The original singular-centre term restricted to the nonzero singular directions. -/
@[expose] def NonzeroSingularCentreRows : Prop := by
  classical
  exact ∀ m ≥ 7, ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (P : Pencil k m) (F : Poly k (m+2)) (ψ : AddChar k ℂ),
    ψ ≠ 1 → geoForm 3 F → P.regular →
    (∀ x : Vec (Alg k) 2, x ≠ 0 → 3 ≤ (x 0 • P.M₀.map (algebraMap k (Alg k)) +
      x 1 • P.M₁.map (algebraMap k (Alg k))).rank) →
    (∀ x, eval x F = quad (P.matrix (back x)) (front x) +
      dot (fun i ↦ eval (back x) (P.b i)) (front x) + eval (back x) P.C) →
    let S := {x : Vec k (m+2) | (P.matrix (back x)).det ≠ 0}
    let singularPart := fun (h x : Vec k (m+2)) (a r : k) ↦
      a*r*(a+r) ≠ 0 ∧ back (m:=m) (n:=2) (x+(r/(a+r)) • h)≠0 ∧
        (P.matrix (back (x+(r/(a+r)) • h))).det = 0
    fitsFifth (fun z ↦ if front z = 0 then 0 else scalarPiece ψ F S singularPart (front z) (back z)) C b
theorem pencilRows_of_nonzeroSingularCentres (remaining : NonzeroSingularCentreRows) : Claim.pencilRows := by
  classical
  apply pencilRows_of_singularCentreRows
  intro m hm
  obtain ⟨C,d,p₀,rest⟩ := remaining m hm
  obtain ⟨b,zeroRows⟩ := ZeroCentre.zeroPiece_fitsFifth m hm
  refine ⟨2+max C 0,b+d,max 3 p₀,?_⟩
  intro k _ _ char P F ψ nt geo reg rank model
  have large : 3<ringChar k := (le_max_left ..).trans_lt char
  have nz (s : ℕ) (pos : 0 < s) (small : s≤3) : (s:k)≠0 := fun z ↦
    (small.trans_lt large).not_ge (Nat.le_of_dvd pos ((ringChar.spec k s).mp z))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  let : NeZero m := ⟨by omega⟩
  have split (a : Vec k m) (t : Vec k 2) := model (Fin.append a t)
  have head (a : Vec k m) (t : Vec k 2) : front (m:=m) (n:=2) (Fin.append a t)=a := funext fun _ ↦ Fin.append_left ..
  have tail (a : Vec k m) (t : Vec k 2) : back (m:=m) (n:=2) (Fin.append a t)=t := funext fun _ ↦ Fin.append_right ..
  simp only [head,tail] at split
  have zero := zeroRows k F geo.1 P split ψ nt
  have other := rest k ((le_max_right ..).trans_lt char) P F ψ nt geo reg rank model
  have total := fitsFifth_add (by norm_num : (0:ℝ)≤2) (le_max_right C 0) zero (other.monoConstant (le_max_left C 0))
  convert total using 2
  rename_i z
  let h : Vec k (m+2) := front z
  let w : Vec k (m+2) := back z
  change (if h=0 then 0 else _) = ZeroCentre.zeroPiece ψ F P h w+(if h=0 then 0 else _)
  by_cases gone : h=0
  · have off : ¬ZeroCentre.regularMember P (back (m:=m) (n:=2) h) := by
      simp [gone,ZeroCentre.regularMember,back,matrix]
    have dead := ZeroCentre.zeroPiece_formula (by omega) ψ nt geo.1 P split h w
    rw [ite_eq_right off] at dead
    rw [ite_eq_left gone,ite_eq_left gone,dead,add_zero]
  · rw [ite_eq_right gone,ite_eq_right gone]
    exact singularCentre_split ψ P F h w

end DimensionGrowth.Pencil
