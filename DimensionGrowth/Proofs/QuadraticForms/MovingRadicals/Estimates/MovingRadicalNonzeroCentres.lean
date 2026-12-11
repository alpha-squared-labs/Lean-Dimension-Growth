/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalZeroCentre
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow

/-! The sole remaining input for the moving branch of `Claim.movingRadicals`, after summing the
zero barycentre in the original displacement and frequency coordinates. -/
public noncomputable section
open Module Matrix MvPolynomial NumberField Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open RegularRadical MovingEightPair

@[expose] def nonzeroCentreRows (N : ℕ) : Prop :=
  ∃ b C p e : ℕ,∀ (k : Type) [Field k] [Fintype k],p<ringChar k → N<ringChar k →
    ∀ (r f : ℕ),4≤r → r+f<N → f≤3 → (f=0 → 5≤r ∧ N+8≤3*r) → (0<f → N+2≤3*r) →
    ∀ (P : Pencil k N) (F : Poly k (N+2)),geoForm 3 F → effective F=N+2 → finrank k P.commonRadical=f →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      (∀ t : Vec (Alg k) 2,t≠0 → 3≤(geometricMember P t).rank) →
      (∀ t : Vec (Alg k) 2,(geometricMember P t).rank≤r) →
    ∀ (I : Fin r ↪ Fin N) (d : ℕ) (D : Poly k 2),r≤d → d≤r+2 → D.IsHomogeneous d → D≠0 →
      (∀ t,eval t D≠0 → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) →
      (0<f → ∃ a∈P.commonRadical,∀ t,eval t D≠0 → eval t (radicalOutput P a)≠0) →
      ∃ (u : ℕ) (E : Poly k 2),0<u ∧ u≤e ∧ E.IsHomogeneous u ∧ E≠0 ∧
        (∀ t,eval t E≠0 → eval t D≠0) ∧ ∀ ψ : AddChar k ℂ,ψ≠1 →
          fitsFifth (fun z ↦ if front z=0 then 0 else scalarPiece ψ F (endpoint {t | eval t E≠0})
            (fun h x a t ↦ a*t*(a+t)≠0 ∧ back (m:=N) (n:=2) (x+(t/(a+t)) • h)≠0) (front z) (back z)) C b

private theorem splitZero {k : Type} [Field k] [Fintype k] {N : ℕ} (ψ : AddChar k ℂ) (F : Poly k (N+2))
    (M : Vec k 2 → Prop) (h w : Vec k (N+2)) :
    scalarPiece ψ F (endpoint {t | M t}) (fun _ _ a b ↦ a*b*(a+b)≠0) h w = zeroOn ψ F M h w +
      scalarPiece ψ F (endpoint {t | M t})
        (fun h x a b ↦ a*b*(a+b)≠0 ∧ back (m:=N) (n:=2) (x+(b/(a+b)) • h)≠0) h w := by
  unfold zeroOn scalarPiece phaseSum
  rw [←mul_add]
  apply congrArg (_ * ·)
  rw [←sum_add_distrib]
  apply sum_congr rfl; intro a _
  rw [←sum_add_distrib]
  apply sum_congr rfl; intro b _
  rw [←sum_add_distrib]
  apply sum_congr rfl; intro x _
  by_cases at0 : back (m:=N) (n:=2) (x+(b/(a+b)) • h)=0 <;> simp [at0,endpoint]

/-- The selected principal endpoint may be refined uniformly before the
character. The nonzero-centre table alone then gives the full ordinary rows. -/
theorem ordinaryRows_of_nonzeroCentres (N : ℕ) (seven : 7≤N) (rows : nonzeroCentreRows N) : ordinaryRows N := by
  obtain ⟨b,C,p,e,more⟩ := rows
  obtain ⟨w,zero⟩ := zeroCentre_fitsFifth N seven
  refine ⟨w+b,5+C,p,e,?_⟩
  intro k _ _ char high r f four moving small empty active P F geo full dim model floor max I d D lo hi hom dn chart live
  have nz (i : ℕ) (pos : 0 < i) (cap : i≤3) : (i:k)≠0 := fun z ↦ (show i < ringChar k by omega).not_ge
    (Nat.le_of_dvd pos ((ringChar.spec k i).mp z))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  have size : 3≤Fintype.card k := (show 3≤ringChar k by omega).trans (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨u,E,pos,cap,homE,nzE,sub,table⟩ := more k char high r f four moving small empty active
    P F geo full dim model floor max I d D lo hi hom dn chart live
  refine ⟨u,E,pos,cap,homE,nzE,sub,?_⟩
  intro ψ nt
  let M := fun t ↦ eval t E≠0
  have first := zero k size P F geo.1 model r I M (fun c nc t ↦ by
    change eval (c • t) E≠0 ↔ eval t E≠0
    rw [homE.eval_smul,mul_ne_zero_iff,and_iff_right (pow_ne_zero _ nc)])
    (fun t ht ↦ (chart t (sub t ht)).2) (fun below ↦ by
      have posF : 0<f := by by_contra! bad; have := (empty (by omega)).1;omega
      obtain ⟨v,hv,van⟩ := live posF
      exact ⟨v,hv,fun t ht ↦ van t (sub t ht)⟩) ψ nt
  have cut := first.of_norm_le (H:=fun z ↦ if front z=0 then 0 else zeroOn ψ F M (front z) (back z))
    (fun z ↦ by split_ifs <;> simp)
  have total := fitsFifth_add (by norm_num : (0:ℝ)≤5) (Nat.cast_nonneg C) cut (table ψ nt)
  rw [Nat.cast_add,Nat.cast_ofNat]
  convert total using 1
  funext z
  by_cases front0 : front (m:=N+2) (n:=N+2) z=0
  · simp [front0]
  · simpa only [ite_eq_right front0] using splitZero ψ F M (front z) (back z)

/-- The original-height `Claim.movingRadicals` estimate over every fixed number field follows
from its nonzero-centre finite-field estimates in the effective coordinates. -/
theorem movingRadicals_of_nonzeroCentres (regular : Claim.largeRegularModuloRadical) (seven : Claim.cubicSevenfolds)
    (rows : ∀ N : ℕ,7≤N → nonzeroCentreRows N) : Claim.movingRadicals :=
  movingRadicals_of_ordinaryRows regular seven (fun N wide ↦ ordinaryRows_of_nonzeroCentres N wide (rows N wide))

end DimensionGrowth.MovingRadical
