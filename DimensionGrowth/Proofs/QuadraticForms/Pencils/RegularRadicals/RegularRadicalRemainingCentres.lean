/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalVeroneseRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalNonzeroRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreRankTwo
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen

/-! The remaining original finite-field estimates in the count for pencils regular modulo the common radical:
nonzero centres on deleted directions at every width, and regular
centres with one active radical output and a rank-six tangent block. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.RegularRadical

@[expose] def deletedPart {k : Type} [Field k] [Fintype k] {N : ℕ} (ψ : AddChar k ℂ)
    (F : Poly k (N+2)) (P : Pencil k N) (h w : Vec k (N+2)) : ℂ :=
  scalarPiece ψ F P.regularRadicalMask (fun h x a r ↦ let t := back (m:=N) (n:=2) (x+(r/(a+r)) • h)
    a*r*(a+r)≠0 ∧ t≠0 ∧ ¬regularDirection P t) h w

@[expose] def remainingCentreRows (N : ℕ) : Prop :=
  ∃ b C p : ℕ,∀ (k : Type) [Field k] [Fintype k],p<ringChar k → N<ringChar k →
    ∀ (m : ℕ),4≤m → m<N → N≤m+3 →
    ∀ (P : Pencil k N) (F : Poly k (N+2)),geoForm 3 F → effective F=N+2 →
      m+finrank k P.commonRadical=N →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      (∃ t : Vec k 2,t≠0 ∧ (P.matrix t).rank=m ∧ (P.matrix t).mulVecLin.ker=P.commonRadical) →
      (∀ t : Vec (Alg k) 2,t≠0 → 3≤(geometricMember P t).rank) →
    ∀ ψ : AddChar k ℂ,ψ≠1 →
      fitsFifth (fun z ↦ if front z=0 then 0 else deletedPart ψ F P (front z) (back z)) C b ∧
      ((m,N)=(6,7) → fitsFifth (fun z ↦ if front z=0 then 0 else regularPart ψ F P (front z) (back z)) C b)

private theorem splitCentre {k : Type} [Field k] [Fintype k] {N : ℕ} (ψ : AddChar k ℂ)
    (F : Poly k (N+2)) (P : Pencil k N) (h w : Vec k (N+2)) :
    scalarPiece ψ F P.regularRadicalMask (fun h x a r ↦ a*r*(a+r)≠0 ∧
      back (m:=N) (n:=2) (x+(r/(a+r)) • h)≠0) h w = regularPart ψ F P h w+deletedPart ψ F P h w := by
  have origin : ¬regularDirection P 0 := by
    rintro ⟨_,a,_,live⟩
    have van := (output_hom P a).eval_smul (0:k) (0:Vec k 2)
    exact live (by simpa using van)
  unfold regularPart deletedPart scalarPiece phaseSum
  rw [←mul_add]
  apply congrArg (_*·)
  rw [←sum_add_distrib]
  apply sum_congr rfl; intro a _
  rw [←sum_add_distrib]
  apply sum_congr rfl; intro r _
  rw [←sum_add_distrib]
  apply sum_congr rfl; intro x _
  let t := back (m:=N) (n:=2) (x+(r/(a+r)) • h)
  by_cases zero : t=0
  · change back (m:=N) (n:=2) (x+(r/(a+r)) • h)=0 at zero
    simp [zero,origin]
  change back (m:=N) (n:=2) (x+(r/(a+r)) • h)≠0 at zero
  by_cases on : regularDirection P (back (m:=N) (n:=2) (x+(r/(a+r)) • h)) <;> simp [zero,on]

theorem nonzeroRows_of_remainingCentres (N : ℕ) (seven : 7≤N) (remaining : remainingCentreRows N) :
    nonzeroCentreRows N := by
  obtain ⟨d,C,p,bounds⟩ := remaining
  let b := max (max 98 ((N+2)+(N+2))) d
  refine ⟨b+d,max 4 C+C,p,?_⟩
  intro k _ _ char large m four active small P F geo full width model reg ranks ψ nt
  have nz (s : ℕ) (pos : 0<s) (small : s≤3) : (s:k)≠0 := fun z ↦
    (show s<ringChar k by omega).not_ge (Nat.le_of_dvd pos ((ringChar.spec k s).mp z))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  have h := bounds k char large m four active small P F geo full width model reg ranks ψ nt
  have regular : fitsFifth (fun z ↦ if front z=0 then 0 else regularPart ψ F P (front z) (back z)) (max 4 C) b := by
    by_cases six : (m,N)=(6,7)
    · exact ((h.2 six).monoConstant (by exact_mod_cast le_max_right 4 C)).enlarge (le_max_right ..)
    by_cases ver : (m,N)=(4,7)
    · obtain ⟨rfl,rfl⟩ : m=4 ∧ N=7 := Prod.mk.inj ver
      have tested := veroneseRegular_fitsFifth geo.1 full (by omega : finrank k P.commonRadical=3) model ψ nt (by omega)
      exact (tested.monoConstant (by exact_mod_cast le_max_left 4 C)).enlarge ((le_max_left ..).trans (le_max_left ..))
    have tested := regularPart_fitsFifth ψ nt (by omega) geo.1 full P model width seven four active small ⟨six,ver⟩
    exact (tested.monoConstant (by exact_mod_cast le_max_left 4 C)).enlarge ((le_max_right ..).trans (le_max_left ..))
  have total := fitsFifth_add (show (0:ℝ)≤max 4 (C:ℝ) from (by norm_num : (0:ℝ)≤4).trans (le_max_left ..)) (Nat.cast_nonneg C) regular h.1
  push_cast
  convert total using 2
  rename_i z
  by_cases off : front (m:=N+2) (n:=N+2) z=0
  · simp only [off,ite_true,add_zero]
  · simp only [off,ite_false]
    exact splitCentre ψ F P _ _

/-- Given the ordinary pencil and sevenfold estimates, the deleted-ray and rank-six
regular-centre bounds give both regular-modulo-radical estimates over number fields. -/
theorem largeRegularModuloRadical_of_remainingCentres (ordinary : Claim.largeRegularPencil)
    (seven : Claim.cubicSevenfolds) (rows : ∀ N : ℕ,7≤N → remainingCentreRows N) :
    Claim.largeRegularModuloRadical :=
  largeRegularModuloRadical_of_nonzeroCentres ordinary seven (fun N width ↦
    nonzeroRows_of_remainingCentres N width (rows N width))

end DimensionGrowth.RegularRadical
