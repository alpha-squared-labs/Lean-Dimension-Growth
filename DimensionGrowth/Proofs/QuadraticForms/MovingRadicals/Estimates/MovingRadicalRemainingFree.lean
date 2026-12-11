/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalSmallPrincipal
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOddRows

/-! The original number-field theorem now requires only the free-scalar
contributions in the small principal charts. -/
public noncomputable section
open Matrix Module MvPolynomial NumberField Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay RegularRadical MovingEightPair

@[expose] def remainingFreeRows (N : ℕ) : Prop :=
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
      (N=7 ∧ r=5 ∨ r=6) → fitsFifth (fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else
        scalarPlaneAverage (freeCurveTerm P F ψ M.test M z)) C b) ∧
     (N=7 → (r=4 ∨ r=5) → (∀ t,M.test t → eta P t≠0) →
      fitsFifth (fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else
        scalarPlaneAverage (freeCurveTerm P F ψ M.test M z)) C b))

theorem smallPrincipal_of_free (N : ℕ) (wide : 7≤N) (narrow : N≤9) (given : remainingFreeRows N) : smallPrincipalRows N := by
  let E := 2*(N+2)
  obtain ⟨A,d,p,free⟩ := given
  obtain ⟨b₅,C₅,p₅,five⟩ := offAndSingleFiveRows E
  obtain ⟨b₆,C₆,p₆,six⟩ := offCurveSixPhysicalRows N E wide narrow
  obtain ⟨b₇,C₇,p₇,seven⟩ := freeEightSevenRows E
  let C := max A (max C₅ (max C₆ C₇))
  let b := max d (max b₅ (max b₆ b₇))
  let P₀ := max p (max p₅ (max p₆ p₇))
  refine ⟨C,b,P₀,?_⟩
  intro k _ _ _ _ large char r f four proper line empty act lo lo' P F geo full dim model floor upper I u H pos cap enough hom nz M chart live ψ nt
  have rest := free k (by dsimp [P₀] at large;omega) char r f four proper line empty act lo lo' P F geo full dim model floor upper
    I u H pos cap enough hom nz chart live ψ nt
  have lift {T : Vec k ((N+2)+(N+2)) → ℂ} {a e : ℕ} (est : fitsFifth T a e) (hc : a≤C) (hb : e≤b) :
      fitsFifth T C b := (est.monoConstant (by exact_mod_cast hc)).enlarge hb
  have high5 : p₅<ringChar k := by dsimp [P₀] at large;omega
  have high6 : p₆<ringChar k := by dsimp [P₀] at large;omega
  have high7 : p₇<ringChar k := by dsimp [P₀] at large;omega
  constructor
  · intro zero van
    have dims := empty zero
    obtain ⟨t,s,ht,hs,apart⟩ := independentOnFiniteOpen H hom nz enough
    have rk := (curveFrequencySpace_rank P M.test t s ht hs apart (by omega : finrank k P.commonRadical≤1)
      (fun h ↦ (by omega : False).elim) (fun t on ↦ (chart t on).1)).2 van
    refine ⟨?_,?_,?_⟩
    · rintro (rfl|rfl)
      · obtain rfl : N=7 := by omega
        have low := five k high5 P I F geo.1 model u H pos cap hom nz chart van (by change finrank k (curveFrequencySpace P M.test)≤3;omega) ψ nt _ (List.mem_cons_self)
        exact lift low (by dsimp [C];omega) (by dsimp [b];omega)
      · exact lift (six k high6 (by omega) P I F geo.1 model u H pos cap hom nz chart van ψ nt) (by dsimp [C];omega) (by dsimp [b];omega)
    · rintro rfl rfl
      have low := five k high5 P I F geo.1 model u H pos cap hom nz chart van (by change finrank k (curveFrequencySpace P M.test)≤3;omega) ψ nt _ (List.mem_cons.mpr (Or.inr List.mem_cons_self))
      exact lift low (by dsimp [C];omega) (by dsimp [b];omega)
    · rintro (a|a|⟨rfl,rfl⟩)
      · exact lift (rest.1 zero van (Or.inl a)) (le_max_left ..) (le_max_left ..)
      · exact lift (rest.1 zero van (Or.inr a.2)) (le_max_left ..) (le_max_left ..)
      · exact lift (seven k high7 P I F geo.1 model u H pos cap hom nz chart van ψ nt) (by dsimp [C];omega) (by dsimp [b];omega)
  · exact fun n r a ↦ lift (rest.2 n r a) (le_max_left ..) (le_max_left ..)

theorem movingRadicals_of_freeRows (regular : Claim.largeRegularModuloRadical) (seven : Claim.cubicSevenfolds)
    (w7 : remainingFreeRows 7) (w8 : remainingFreeRows 8) (w9 : remainingFreeRows 9) : Claim.movingRadicals :=
  movingRadicals_of_threeWidths regular seven (smallPrincipal_of_free 7 (by decide) (by decide) w7)
    (smallPrincipal_of_free 8 (by decide) (by decide) w8) (smallPrincipal_of_free 9 (by decide) (by decide) w9)

end DimensionGrowth.MovingRadical
