/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularZeroRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularTenIntegral
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularPencilCentre

/-! The remaining finite-field input for `Claim.sixVariableRegularPencil` has nonzero normal
barycentre in the same determinant mask, shift and frequency. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixRegular
open ZeroCentre

def nonzeroCentreRows : Prop :=
  ∃ (d p₀ : ℕ) (C : ℝ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] (H : Poly k 8) (P : Pencil k 6),
    p₀<ringChar k → geoForm 3 H → effective H=8 → P.regular → P.minRank 3 →
    (∀ t,t≠0 → 3≤(MovingEightPair.geometricMember P t).rank) →
    (∀ x t,eval (Fin.append x t) H=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (ψ : AddChar k ℂ), ψ≠1 →
      let S := {x : Vec k 8 | (P.matrix (back (m:=6) (n:=2) x)).det≠0}
      fitsFifth (n:=8) (fun z ↦ if front z=0 then 0 else
        scalarPiece ψ H S (fun h x b r ↦ b*r*(b+r)≠0 ∧ back (m:=6) (n:=2) (x+(r/(b+r)) • h)≠0)
          (front z) (back z)) C d

theorem nonopposite_of_nonzeroCentre (residual : nonzeroCentreRows) : nonoppositeRows := by
  obtain ⟨d,p₀,C,nonneg,rest⟩ := residual
  obtain ⟨b,zeroRows⟩ := zeroPiece_fitsFifth
  refine ⟨b+d,max 3 p₀,2+C,by linarith,?_⟩
  intro k _ _ H P char geo eff regular low geom model ψ nt S
  have large : 3<ringChar k := (le_max_left ..).trans_lt char
  have nz (m : ℕ) (mpos : 0<m) (small : m≤3) : (m:k)≠0 := fun z ↦
    (small.trans_lt large).not_ge (Nat.le_of_dvd mpos ((ringChar.spec k m).mp z))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  have first := zeroRows k H geo.1 P model ψ nt
  have second := rest k H P ((le_max_right ..).trans_lt char) geo eff regular low geom model ψ nt
  have sum := fitsFifth_add (by norm_num : (0:ℝ)≤2) nonneg first second
  convert sum using 2
  rename_i z
  let h : Vec k 8 := front z
  let w : Vec k 8 := back z
  by_cases gone : h=0
  · have off : ¬ SixRegularPencil.regularAt P (back (m:=6) (n:=2) h) := by
      simp [gone,SixRegularPencil.regularAt,back,Pencil.matrix]
    have dead := zeroPiece_formula ψ nt geo.1 P model h w
    rw [ite_eq_right off] at dead
    change (if h=0 then 0 else _) = zeroPiece ψ H P h w + (if h=0 then 0 else _)
    rw [ite_eq_left gone,ite_eq_left gone,dead,add_zero]
  · change (if h=0 then 0 else _) = zeroPiece ψ H P h w + (if h=0 then 0 else _)
    rw [ite_eq_right gone,ite_eq_right gone]
    exact split_nonopposite ψ H P h w

end DimensionGrowth.SixRegular
