/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantTwistTrace
public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantTwistSupport
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularExceptionalRows

/-! The ordinary regular-centre trace on the two ground-field conics.
The nonsquare and the additive character are fixed before the single closed
frequency set is chosen. -/
public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixRegular
open RatioLeray SixRegularPencil
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] pencilPhase

/-- The ordinary average on the two rational conics of the fixed pencil. -/
@[expose] def OrdinaryConicAverageBoundAt {k : Type} [Field k] [Fintype k] (P : Pencil k 6) (b C : ℕ) : Prop :=
  ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ d : k, d ≠ 0 →
  ∃ E : Set (Vec (Alg k) 8), algebraicSet E ∧ E ≠ Set.univ ∧ complexity E b ∧
    ∀ (F : Poly k 8) (h w : Vec k 8) (U : k), U ≠ 0 → U ∉ constantScalars F P h w →
      U ∉ exceptionalScalars F P h w E →
      ‖conicAverage U d (characterTerm ψ F P h w U)‖ ≤ C*residueSize k^2

private theorem conicAverage_of_twistBounds :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k], 2 < ringChar k →
      ∀ (P : Pencil k 6), P.regular → ∀ C : ℕ,
        RationalTwistBoundsAt P C → OrdinaryConicAverageBoundAt P b C := by
  obtain ⟨b,support⟩ := determinantTwists_commonSupport
  refine ⟨b,?_⟩
  intro k _ _ large P reg C bound ψ nt d nd
  let j := algebraMap k (Alg k)
  let G := geometricPencil P
  let δ := Units.mk0 (j d) ((map_ne_zero j).mpr nd)
  obtain ⟨E,cl,prop,cx,out⟩ := support k (by omega) G (geometricPencil_regular_of_regular P reg) ψ nt δ
  refine ⟨E,cl,prop,cx,?_⟩
  intro F h w U nu nc nexc
  let f := w+U • gradientAt F h
  let ξ := extendVec j f
  let κ := 2*U*eval h F+dot w h
  let c := U*eval h F
  let x := extendVec j h
  let y := extendVec j w
  have shift : ξ=y+j U • gradientAt (geometric F) x := by
    funext i
    change j (w i+U*eval h (pderiv i F))=j (w i)+j U*eval x (pderiv i (MvPolynomial.map j F))
    rw [map_add,map_mul,MvPolynomial.map_eval,pderiv_map]; rfl
  have coeff : j κ = 2*j U*eval x (geometric F)+dot y x := by
    change j (2*U*eval h F+dot w h) = _
    simp only [dot,map_add,map_mul,map_ofNat,map_sum,MvPolynomial.map_eval]
    rfl
  have flat : ¬∃ c,∀ t,regularAt G t → pencilPhase G (front (m:=6) (n:=2) ξ) (back (m:=6) (n:=2) ξ) t=c := by
    intro H
    apply nc
    apply mem_filter.mpr
    refine ⟨mem_univ _,nu,?_⟩
    change ∃ c,∀ t,regularAt G t → pencilPhase G (front (m:=6) (n:=2) (y+j U • gradientAt (geometric F) x))
      (back (m:=6) (n:=2) (y+j U • gradientAt (geometric F) x)) t=c
    rwa [←shift]
  have ordinary : κ ≠ 0 ∨ ξ ∉ E := by
    by_cases nz : κ=0
    · refine Or.inr fun hz ↦ nexc (mem_filter.mpr ⟨mem_univ _,nu,nc,?_,shift ▸ hz⟩)
      rw [←coeff,nz,map_zero]
    · exact Or.inl nz
  let Z := determinantExceptionalSet G ψ
  let T (a : k) := ratioTrace ψ P (a⁻¹ • front (n:=2) f) (a⁻¹ • back (m:=6) f) U a (-κ) c
  have each (a : k) (nz : a ≠ 0) (away : κ ≠ 0 ∨ (j a)⁻¹ • ξ ∉ Z) :
      ‖T a‖ ≤ C*residueSize k^2 := by
    let v := front (n:=2) f
    let l := back (m:=6) (n:=2) f
    have scale {n : ℕ} (z : Vec k n) : extendVec j (a⁻¹ • z) = (j a)⁻¹ • extendVec j z := by
      funext i
      change j (a⁻¹*z i) = (j a)⁻¹*j (z i)
      rw [map_mul,map_inv₀]
    have full : Fin.append (extendVec j (a⁻¹ • v)) (extendVec j (a⁻¹ • l)) = (j a)⁻¹ • ξ := by
      rw [scale,scale]
      exact Fin.append_castAdd_natAdd (m:=6) (n:=2) (f:= (j a)⁻¹ • ξ)
    have nonconstant : ¬∃ c,∀ t,regularAt G t →
        pencilPhase G (extendVec j (a⁻¹ • v)) (extendVec j (a⁻¹ • l)) t = c := by
      rw [scale,scale]
      exact fun H ↦ flat ((geometricTwist_constant_iff G _ _ (j a) ((map_ne_zero j).mpr nz)).mp H)
    apply (bound (a⁻¹ • v) (a⁻¹ • l) U a κ c nu nz nonconstant ψ nt).2
    rwa [full]
  have both := ordinary.imp_right (out ξ)
  have first := each 1 one_ne_zero (both.imp_right (fun h ↦ by simpa using h.1))
  have second := each d nd (both.imp_right (fun h ↦ h.2))
  have avg : conicAverage U d (characterTerm ψ F P h w U) = (T 1 + T d)/2 := by
    simpa only [T,inv_one,one_smul] using conicAverage_eq_ratioTraces ψ F P h w nu d
  rw [avg,norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  exact (norm_add_le _ _).trans ((add_le_add first second).trans_eq (by ring))

theorem ordinaryConicAverage_bound :
    ∃ b p₀ C : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (P : Pencil k 6), P.regular → ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ d : k, d ≠ 0 →
      ∃ E : Set (Vec (Alg k) 8), algebraicSet E ∧ E ≠ Set.univ ∧ complexity E b ∧
        ∀ (F : Poly k 8) (h w : Vec k 8) (U : k), U ≠ 0 → U ∉ constantScalars F P h w →
          U ∉ exceptionalScalars F P h w E →
          ‖conicAverage U d (characterTerm ψ F P h w U)‖ ≤ C*residueSize k^2 := by
  obtain ⟨b,average⟩ := conicAverage_of_twistBounds
  obtain ⟨C,p,twists⟩ := determinantRationalTwist_bounds
  refine ⟨b,max p 2,C,fun k _ _ large P reg ↦ average k (by omega) P reg C ?_⟩
  exact fun v l U d κ c ↦ twists k (by omega) P v l U d κ c reg

/-- The ordinary average for the regular geometric pencils in `Claim.sixVariableRegularPencil`
uses both rational twists of its given `Claim.ratioDescent` descent. -/
theorem ordinaryConicAverage_bound_of_ratioDescent (descent : Claim.ratioDescent referenceEtale) :
    ∃ b p₀ C : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (P : Pencil k 6), P.regular → (geometricPencil P).minRank 3 → OrdinaryConicAverageBoundAt P b C := by
  obtain ⟨b,average⟩ := conicAverage_of_twistBounds
  obtain ⟨C,p,twists⟩ := determinantRationalTwist_bounds_of_ratioDescent descent
  exact ⟨b,max p 2,C,fun k _ _ large P reg minimum ↦
    average k (by omega) P reg C (twists k (by omega) P reg minimum)⟩

end DimensionGrowth.SixRegular
