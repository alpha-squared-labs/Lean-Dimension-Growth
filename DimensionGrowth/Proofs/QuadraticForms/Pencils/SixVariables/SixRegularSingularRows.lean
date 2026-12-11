/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRankFourRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularOddSingularRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularExceptionalRows
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRegularSingularRays

/-! Bounds for the nonzero singular centres of a six-variable regular pencil
in the six-variable regular-pencil count. The reduction uses the regular-centre rows on nonexceptional
scales with geometrically nonconstant phase. -/
public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixRegular
open SixRegularPencil

/-- Field-independent bounds for the full original nonzero singular-centre
sum, including arbitrary square or repeated determinant factors. -/
theorem singularPiece_fitsFifth :
    ∃ B : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],3≤Fintype.card k →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 → ∀ (F : Poly k 8),F.IsHomogeneous 3 →
    ∀ (P : Pencil k 6),P.regular → P.minRank 3 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    fitsFifth (n:=8) (fun z ↦ if front z=0 then 0 else singularPiece ψ F P (front z) (back z)) 138 B := by
  obtain ⟨b₃,three⟩ := rankThree_singularRay_rows
  obtain ⟨b₄,four⟩ := rankFour_singularRay_rows
  let b := max b₃ (max b₄ 16)
  refine ⟨16+6*b,?_⟩
  intro k _ _ _ _ card ψ nt odd F hom P reg minimum model
  let D := singularRays P
  let G (γ : Point k 2) (z : Vec k 16) := if front (n:=8) z=0 then 0 else rayPiece ψ F P γ.rep (front (n:=8) z) (back (m:=8) z)
  have unsplit (z : Vec k 8) : eval z F=quad (P.matrix (back (m:=6) z)) (front (n:=2) z)+
      dot (fun i ↦ eval (back (m:=6) z) (P.b i)) (front (n:=2) z)+eval (back (m:=6) z) P.C := by
    have eq := model (front (n:=2) z) (back (m:=6) z)
    rwa [show Fin.append (m:=6) (n:=2) (front (m:=6) (n:=2) z) (back (m:=6) (n:=2) z)=z from Fin.append_castAdd_natAdd (m:=6) (n:=2) (f:=z)] at eq
  have sheet (γ : Point k 2) (member : γ∈D) : fitsFifth (n:=8) (G γ) 23 b := by
    have bound := minimum γ.rep γ.rep_ne_zero
    rcases (show (P.matrix γ.rep).rank=3 ∨ (P.matrix γ.rep).rank=4 ∨ 5≤(P.matrix γ.rep).rank by omega) with h|h|h
    · exact (three k card ψ nt odd F hom P reg unsplit γ member h).enlarge (le_max_left ..)
    · exact (four k card ψ nt odd F hom P reg unsplit γ member h).enlarge ((le_max_left ..).trans (le_max_right ..))
    · exact (high_singularRay_rows ψ nt odd F hom P reg model γ member h).enlarge ((le_max_right ..).trans (le_max_right ..))
  have total := Pencil.sumRayTables (n:=8) (by decide) D G (by norm_num : (0:ℝ)≤23) b sheet
  have cap : D.card≤6 := singularRays_card P reg
  have capR : (D.card:ℝ)≤6 := by exact_mod_cast cap
  have sumBd := (total.monoConstant (show 23*(D.card:ℝ)≤138 by linarith)).enlarge
    (Nat.add_le_add_left (Nat.mul_le_mul_right b cap) 16)
  convert sumBd using 2
  rename_i z
  by_cases gone : front (m:=8) (n:=8) z=0
  · simp [G,gone]
  · simp only [G,gone,ite_false]
    exact singularPiece_eq_raySum ψ F P (front z) (back z)

/-- The only remaining scales have regular centre. The closed exceptional
frequency set is still chosen before the additive character. -/
def ordinaryRegularRows : Prop :=
  ∃ (b d p₀ : ℕ) (C : ℝ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 8) (P : Pencil k 6),
    p₀<ringChar k → geoForm 3 F → effective F=8 → P.regular → P.minRank 3 →
    (∀ t,t≠0 → 3≤(MovingEightPair.geometricMember P t).rank) →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∃ E : Set (Vec (Alg k) 8),algebraicSet E ∧ E≠Set.univ ∧ complexity E b ∧
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=8) (fun z ↦ if front z=0 then 0 else
        regularScalesPiece ψ F P (front z) (back z) (((univ.filter (·≠(0:k))) \ constantScalars F P (front z) (back z)) \
          exceptionalScalars F P (front z) (back z) E)) C d

theorem ordinaryResidualRows_of_regular (remaining : ordinaryRegularRows) : ordinaryResidualRows := by
  obtain ⟨b,d,p,C,nc,regular⟩ := remaining
  obtain ⟨B,singular⟩ := singularPiece_fitsFifth
  refine ⟨b,B+d,max 3 p,138+C,by linarith,?_⟩
  intro k _ _ F P large geo eff reg low rank model
  have ch : 3<ringChar k := (le_max_left ..).trans_lt large
  have nz (s : ℕ) (pos : 0<s) (small : s≤3) : (s:k)≠0 := fun zero ↦
    (small.trans_lt ch).not_ge (Nat.le_of_dvd pos ((ringChar.spec k s).mp zero))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  have card : 3≤Fintype.card k := (show 3≤ringChar k by omega).trans (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨E,closed,proper,complex,rest⟩ := regular k F P ((le_max_right ..).trans_lt large) geo eff reg low rank model
  refine ⟨E,closed,proper,complex,?_⟩
  intro ψ nt
  have both := fitsFifth_add (by norm_num : (0:ℝ)≤138) nc (singular k card ψ nt (by omega) F geo.1 P reg low model) (rest ψ nt)
  convert both using 2
  rename_i z
  by_cases zero : front (m:=8) (n:=8) z=0 <;> simp only [zero,ite_true,ite_false,ordinaryResidual,zero_add]

end DimensionGrowth.SixRegular
