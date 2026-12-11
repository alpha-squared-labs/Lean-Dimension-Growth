/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRemainingCentres
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRankSixRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreRankTwo
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables

/-! The remaining residue-field premise for the count for pencils regular modulo the common
radical after completing the regular centres at every width. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.RegularRadical

@[expose] def deletedRayRows (N : ℕ) : Prop :=
  ∃ b C p : ℕ,∀ (k : Type) [Field k] [Fintype k],p < ringChar k → N < ringChar k →
    ∀ (m : ℕ), 4 ≤ m → m < N → N ≤ m+3 →
    ∀ (P : Pencil k N) (F : Poly k (N+2)),geoForm 3 F → effective F=N+2 →
      m+finrank k P.commonRadical=N →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      (∃ t : Vec k 2,t≠0 ∧ (P.matrix t).rank=m ∧ (P.matrix t).mulVecLin.ker=P.commonRadical) →
      (∀ t : Vec (Alg k) 2,t≠0 → 3≤(geometricMember P t).rank) →
    ∀ ψ : AddChar k ℂ,ψ≠1 →
      fitsFifth (fun z ↦ if front z=0 then 0 else deletedPart ψ F P (front z) (back z)) C b

theorem remainingCentreRows_of_deletedRays (N : ℕ) (rays : deletedRayRows N) : remainingCentreRows N := by
  obtain ⟨b,C,p,all⟩ := rays
  obtain ⟨d,D,s,six⟩ := rankSixRegular_fitsFifth
  refine ⟨max b d,max C D,max p s,?_⟩
  intro k _ _ char large m four active small P F geo full width model reg ranks ψ nt
  have deleted := all k ((le_max_left ..).trans_lt char) large m four active small P F geo full width model reg ranks ψ nt
  refine ⟨(deleted.monoConstant (by exact_mod_cast le_max_left C D)).enlarge (le_max_left ..),?_⟩
  intro critical
  obtain ⟨rfl,rfl⟩ : m=6 ∧ N=7 := Prod.mk.inj critical
  have nz (i : ℕ) (lo : 0 < i) (hi : i ≤ 3) : (i:k)≠0 := fun v ↦
    (show i < ringChar k by omega).not_ge (Nat.le_of_dvd lo ((ringChar.spec k i).mp v))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  obtain ⟨t,_,atRank,_⟩ := reg
  have regular := six k ((le_max_right ..).trans_lt char) (by omega) P F geo.1 full width model ⟨t,atRank⟩ ψ nt
  exact (regular.monoConstant (by exact_mod_cast le_max_right C D)).enlarge (le_max_right ..)

/-- Both original number-field bounds reduce to the nonzero deleted rays alone, with
`Claim.cubicSevenfolds` for nine effective variables and `Claim.largeRegularPencil` for zero
radical. -/
theorem largeRegularModuloRadical_of_deletedRays (ordinary : Claim.largeRegularPencil)
    (seven : Claim.cubicSevenfolds) (rays : ∀ N : ℕ,7≤N → deletedRayRows N) :
    Claim.largeRegularModuloRadical :=
  largeRegularModuloRadical_of_remainingCentres ordinary seven
    (fun N wide ↦ remainingCentreRows_of_deletedRays N (rays N wide))

end DimensionGrowth.RegularRadical
