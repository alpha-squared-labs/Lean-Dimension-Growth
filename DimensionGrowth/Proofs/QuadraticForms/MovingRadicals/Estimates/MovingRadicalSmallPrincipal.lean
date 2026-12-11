/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalSmallPlanes
import all DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalSmallPlanes

/-! Only explicitly bounded widths and ranks remain in the original
number-field input, with the actual endpoint and both scalar coordinates. -/
public noncomputable section
open Matrix Module MvPolynomial NumberField Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay RegularRadical MovingEightPair

@[expose] def smallPrincipalRows (N : ℕ) : Prop :=
  ∃ (C b p : ℕ),∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
    p<ringChar k → N<ringChar k →
    ∀ (r f : ℕ),4≤r → r+f<N → f≤1 → (f=0 → 5≤r ∧ N+8≤3*r) → (0<f → N+2≤3*r) →
    3*r<N+18 → (0<f → 3*r<N+12) →
    ∀ (P : Pencil k N) (F : Poly k (N+2)),geoForm 3 F → effective F=N+2 → finrank k P.commonRadical=f →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    (∀ t : Vec (Alg k) 2,t≠0 → 3≤(geometricMember P t).rank) →
    (∀ t : Vec (Alg k) 2,(geometricMember P t).rank≤r) →
    ∀ (I : Fin r ↪ Fin N) (u : ℕ) (E : Poly k 2) (pos : 0<u),u≤2*(N+2) → u+1≤Fintype.card k →
    ∀ (hom : E.IsHomogeneous u),E≠0 →
    let M := EndpointOpen.ofForm E hom pos
    (∀ t,M.test t → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) →
    (0<f → ∃ a∈P.commonRadical,∀ t,M.test t → eval t (radicalOutput P a)≠0) →
    ∀ ψ : AddChar k ℂ,ψ≠1 →
    ((f=0 → (∀ t,M.test t → eta P t=0) →
      smallPlaneRows (r:=r) C b P F M ψ) ∧
     (N=7 → (r=4 ∨ r=5) → (∀ t,M.test t → eta P t≠0) →
      fitsFifth (fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else
        scalarPlaneAverage (freeCurveTerm P F ψ M.test M z)) C b))

theorem pendingPrincipal_of_small (N : ℕ) (wide : 7≤N) (small : smallPrincipalRows N) : pendingPrincipalRows N := by
  obtain ⟨C,b,p,input⟩ := small
  let good (r : ℕ) := 5≤r ∧ r<N ∧ N+8≤3*r
  let R := {i : Fin (N+1) // good i.val}
  have per (i : R) := remainingZeroPieces N i.val C b wide i.property.1 i.property.2.1 i.property.2.2
  choose c d rows using per
  let A := max C (univ.sup c)
  let B := max b (univ.sup d)
  refine ⟨A,B,p,?_⟩
  intro k _ _ _ _ high large r f four proper line empty act lo lo' P F geo full dim model floor upper I u E pos cap enough hom nz M chart live ψ nt
  have last := input k high large r f four proper line empty act lo lo' P F geo full dim model floor upper I u E pos cap enough hom nz chart live ψ nt
  constructor
  · intro zero van
    obtain ⟨five,near⟩ := empty zero
    let i : R := ⟨⟨r,by omega⟩,five,by change r<N;omega,near⟩
    have field : ringChar k≤Fintype.card k := Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k))
    obtain ⟨a,a',ha,ha',apart⟩ := independentOnFiniteOpen E hom nz enough
    have est := rows i k (by omega) (by omega) P F geo.1 full (dim.trans zero) model upper I M chart van a a' ha ha' apart ψ nt (last.1 zero van)
    exact (est.monoConstant (by exact_mod_cast ((le_sup (f:=c) (mem_univ i)).trans (le_max_right C _)))).enlarge
      ((le_sup (f:=d) (mem_univ i)).trans (le_max_right b _))
  · intro seven pair active
    exact ((last.2 seven pair active).monoConstant (by exact_mod_cast (le_max_left C (univ.sup c)))).enlarge (le_max_left ..)

theorem movingRadicals_of_smallPrincipal (regular : Claim.largeRegularModuloRadical) (seven : Claim.cubicSevenfolds)
    (small : ∀ N : ℕ,7≤N → smallPrincipalRows N) : Claim.movingRadicals :=
  movingRadicals_of_pendingPrincipal regular seven (fun N wide ↦ pendingPrincipal_of_small N wide (small N wide))

/-- In at least twelve effective variables, the local principal chart
has no remaining exceptional rank or width. -/
theorem smallPrincipalRows_wide (N : ℕ) (large : 10≤N) : smallPrincipalRows N := by
  refine ⟨0,0,0,?_⟩
  intro k _ _ _ _ _ _ r f four proper line empty act lo lo' P F geo full dim model floor upper I u E pos cap enough hom nz M chart live ψ nt
  constructor
  · intro zero van
    obtain ⟨p,q,hp,hq,apart⟩ := independentOnFiniteOpen E hom nz enough
    have iso := residueMovingKernel_rank P p q apart (chart p hp).1 (chart q hq).1 upper
    rw [dim,zero,Nat.sub_zero] at iso
    exact ⟨fun pair ↦ (by omega : False).elim,fun seven _ ↦ (by omega : False).elim,fun boundary ↦ (by omega : False).elim⟩
  · intro seven;omega

theorem movingRadicals_of_threeWidths (regular : Claim.largeRegularModuloRadical) (seven : Claim.cubicSevenfolds)
    (w7 : smallPrincipalRows 7) (w8 : smallPrincipalRows 8) (w9 : smallPrincipalRows 9) : Claim.movingRadicals := by
  apply movingRadicals_of_smallPrincipal regular seven
  intro N wide
  rcases (show N=7 ∨ N=8 ∨ N=9 ∨ 10≤N by omega) with rfl|rfl|rfl|big
  · exact w7
  · exact w8
  · exact w9
  · exact smallPrincipalRows_wide _ big

end DimensionGrowth.MovingRadical
