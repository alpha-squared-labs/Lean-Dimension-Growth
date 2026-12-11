/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSingularRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularProjectiveRows
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularExceptionalRows
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports

/-! Assemble the original six-pencil transform character by character.
The ordinary scale bound is uniform in the character and in the pencil.
Its proper exceptional frequency set may be chosen after the character. -/
public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixRegular
open SixRegularPencil

/-- The pointwise ordinary bound allows a separate bounded proper frequency
set for each nontrivial additive character. -/
@[expose] def characterOrdinaryRegularBound : Prop :=
  ∃ (b p₀ : ℕ) (C : ℝ), 0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 8) (P : Pencil k 6),
    p₀<ringChar k → geoForm 3 F → effective F=8 → P.regular → P.minRank 3 →
    (∀ t,t≠0 → 3≤(MovingEightPair.geometricMember P t).rank) →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (ψ : AddChar k ℂ), ψ≠1 →
      ∃ E : Set (Vec (Alg k) 8), algebraicSet E ∧ E≠Set.univ ∧ complexity E b ∧
        ∀ h w : Vec k 8, h≠0 → ‖regularScalesPiece ψ F P h w
          (((univ.filter (·≠(0:k))) \ constantScalars F P h w) \ exceptionalScalars F P h w E)‖ ≤ C*(residueSize k)^4

private theorem fitsFifth_of_four {k : Type} [Field k] [Fintype k]
    (G : Vec k (8+8) → ℂ) (C : ℝ) (bound : ∀ z, ‖G z‖ ≤ C*(residueSize k)^4) :
    fitsFifth (n:=8) G C 49 := by
  let whole : Chart (Alg k) 16 := ⟨[],[]⟩
  have complex : complexity (Set.univ : Set (Vec (Alg k) 16)) 16 :=
    ⟨by decide,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
  apply fitsFifth_of_finiteSupports (b:=16) (fun _ : Unit ↦ ((4:ℝ),0)) (fun _ ↦ Set.univ)
  · intro i; norm_num
  · intro i; decide
  · intro i; exact complex
  · intro i; exact Or.inr ⟨by decide,by simp [affineDim_univ]⟩
  intro z
  refine ⟨(),Set.mem_univ _,?_⟩
  simpa only [Real.rpow_ofNat] using bound z

/-- The original nonconstant transform is the sum of the singular centres,
the exceptional regular scales and the pointwise ordinary term. -/
theorem nonconstantResidualRows_of_characterOrdinaryBound (bound : characterOrdinaryRegularBound) :
    nonconstantResidualRows := by
  obtain ⟨b,p,C,nc,regular⟩ := bound
  obtain ⟨bs,singular⟩ := singularPiece_fitsFifth
  obtain ⟨be,A,na,exceptional⟩ := exceptionalScales_fitsFifth b
  refine ⟨be+(bs+49),max 3 p,A+(138+C),by linarith,?_⟩
  intro k _ _ F P large geo eff reg low rank model ψ nt
  have ch : 3<ringChar k := (le_max_left ..).trans_lt large
  have nz (s : ℕ) (pos : 0<s) (small : s≤3) : (s:k)≠0 := fun zero ↦
    (small.trans_lt ch).not_ge (Nat.le_of_dvd pos ((ringChar.spec k s).mp zero))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  have card : 3≤Fintype.card k := (show 3≤ringChar k by omega).trans (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨E,closed,proper,complex,ordinary⟩ := regular k F P ((le_max_right ..).trans_lt large) geo eff reg low rank model ψ nt
  let ordinaryScales (h w : Vec k 8) := ((univ.filter (·≠(0:k))) \ constantScalars F P h w) \ exceptionalScalars F P h w E
  let G (z : Vec k 16) := if front (n:=8) z=0 then 0 else
    regularScalesPiece ψ F P (front (n:=8) z) (back (m:=8) z) (ordinaryScales (front (n:=8) z) (back (m:=8) z))
  have uniform : fitsFifth (n:=8) G C 49 := fitsFifth_of_four G C fun z ↦ by
    by_cases dead : front (m:=8) (n:=8) z=0
    · simpa only [G,dead,ite_true,norm_zero] using (mul_nonneg nc (by positivity : 0≤(residueSize k)^4))
    · simpa only [G,dead,ite_false] using ordinary (front z) (back z) dead
  let H (z : Vec k 16) := regularScalesPiece ψ F P (front (n:=8) z) (back (m:=8) z)
    (exceptionalScalars F P (front (n:=8) z) (back (m:=8) z) E)
  have exceptionalRows := exceptional k F P geo reg model E closed proper complex ψ nt (by omega)
  have trimmed : fitsFifth (n:=8) (fun z ↦ if front (n:=8) z=0 then 0 else H z) A be :=
    exceptionalRows.of_norm_le (fun z ↦ by split_ifs <;> simp [H])
  have singularRows := singular k card ψ nt (by omega) F geo.1 P reg low model
  have rest := fitsFifth_add (by norm_num : (0:ℝ)≤138) nc singularRows uniform
  apply (fitsFifth_add na (show (0:ℝ)≤138+C by linarith) trimmed rest).of_norm_le
  intro z
  by_cases dead : front (m:=8) (n:=8) z=0
  · simp [G,dead]
  · simp only [G,dead,ite_false]
    exact (congrArg norm (splitExceptional ψ F P (front z) (back z) E)).le

/-- The finite-field bound and the sevenfold premise give both number-field
claims in every original dimension, including an arbitrary vertex. -/
theorem regularPencils_of_characterOrdinaryBound (seven : Claim.cubicSevenfolds) (bound : characterOrdinaryRegularBound) :
    Claim.sixVariableRegularPencil ∧ Claim.eightVariableRegularQuotient := by
  have rows := nonconstantResidualRows_of_characterOrdinaryBound bound
  have six := regularPencil_of_nonopposite seven (nonopposite_of_nonzeroCentre (nonzeroCentreRows_of_nonconstantResidual rows))
  exact ⟨six,(eightVariableRegularQuotient_iff_sixPencil seven).mpr six⟩

end DimensionGrowth.SixRegular
