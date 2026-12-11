/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularConstantRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularNonzeroCentre
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow

/-! After separating the two proved regular constant-phase rows, the
remaining local transform has nonzero singular centres and regular
centres with geometrically nonconstant phase. -/
@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixRegular
open SixRegularPencil
variable {k : Type} [Field k] [Fintype k]

def singularPiece (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) : ℂ :=
  scalarPiece ψ F {x | regularAt P (back (m:=6) (n:=2) x)} (fun h x a b ↦
    let t := back (m:=6) (n:=2) (x+(b/(a+b)) • h)
    a*b*(a+b)≠0 ∧ t≠0 ∧ ¬regularAt P t) h w

def nonconstantResidual (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) : ℂ :=
  singularPiece ψ F P h w+regularScalesPiece ψ F P h w ((univ.filter (·≠(0:k))) \ constantScalars F P h w)

theorem nonzeroPiece_split (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) :
    let S := {x | regularAt P (back (m:=6) (n:=2) x)}
    scalarPiece ψ F S (fun h x a b ↦ a*b*(a+b)≠0 ∧ back (m:=6) (n:=2) (x+(b/(a+b)) • h)≠0) h w=
    constantPiece ψ F P h w+nonconstantResidual ψ F P h w := by
  intro S
  rw [nonconstantResidual,add_left_comm,←maskedRegularPiece_split]
  unfold singularPiece maskedRegularPiece scalarPiece phaseSum
  rw [←mul_add]; apply congrArg (_*·)
  rw [←sum_add_distrib]; apply sum_congr rfl; intro a _
  rw [←sum_add_distrib]; apply sum_congr rfl; intro b _
  rw [←sum_add_distrib]; apply sum_congr rfl; intro x _
  simp only [Set.mem_ofPred_eq]
  by_cases zero : back (m:=6) (n:=2) (x+(b/(a+b)) • h)=0
  · simp [zero,regularAt,Pencil.matrix]
  · by_cases on : regularAt P (back (m:=6) (n:=2) (x+(b/(a+b)) • h)) <;> simp [S,zero,on]

def nonconstantResidualRows : Prop :=
  ∃ (d p₀ : ℕ) (C : ℝ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 8) (P : Pencil k 6),
    p₀<ringChar k → geoForm 3 F → effective F=8 → P.regular → P.minRank 3 →
    (∀ t,t≠0 → 3≤(MovingEightPair.geometricMember P t).rank) →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=8) (fun z ↦ if front z=0 then 0 else
      nonconstantResidual ψ F P (front z) (back z)) C d

theorem nonzeroCentreRows_of_nonconstantResidual (remaining : nonconstantResidualRows) : nonzeroCentreRows := by
  obtain ⟨d,p,C,nc,rest⟩ := remaining
  refine ⟨96+d,max 7 p,2+C,by linarith,?_⟩
  intro k _ _ F P large geo eff reg low rank model ψ nt S
  have ch : 7<ringChar k := (le_max_left ..).trans_lt large
  have size : 8≤Fintype.card k := (show 8≤ringChar k by omega).trans
    (Nat.le_of_dvd Fintype.card_pos (ringChar.dvd (FiniteField.cast_card_eq_zero k)))
  have nz (m : ℕ) (positive : 0<m) (small : m≤7) : (m:k)≠0 := fun zero ↦
    (small.trans_lt ch).not_ge (Nat.le_of_dvd positive ((ringChar.spec k m).mp zero))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (3:k))⟩
  have first := constantPiece_fitsFifth F P geo.1 model reg rank size ψ nt (by omega)
  have trim : fitsFifth (n:=8) (fun z ↦ if front z=0 then 0 else constantPiece ψ F P (front z) (back z)) 2 96 :=
    first.of_norm_le (fun z ↦ by split_ifs <;> simp)
  have second := rest k F P ((le_max_right ..).trans_lt large) geo eff reg low rank model ψ nt
  have joined := fitsFifth_add (by norm_num : (0:ℝ)≤2) nc trim second
  apply joined.of_norm_le; intro z
  by_cases dead : front (n:=8) (m:=8) z=0
  · simp [dead]
  · simp only [dead,ite_false]
    exact (congrArg norm (nonzeroPiece_split ψ F P (front z) (back z))).le

end DimensionGrowth.SixRegular
