/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalRemainingFree
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalFreePlaneFourier

/-! The original number-field theorem now requires only the free-scalar
contributions in the small principal charts. -/
public noncomputable section
open Matrix Module MvPolynomial NumberField Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay RegularRadical MovingEightPair

@[expose] def finalFreeRows (N : ℕ) : Prop :=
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
      N=7 → r=6 → 4≤finrank k (curveFrequencySpace P M.test) → fitsFifth (fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else
        scalarPlaneAverage (freeCurveTerm P F ψ M.test M z)) C b) ∧
     (N=7 → (r=4 ∨ r=5) → (∀ t,M.test t → eta P t≠0) →
      fitsFifth (fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else
        scalarPlaneAverage (freeCurveTerm P F ψ M.test M z)) C b))

private theorem sixPlanes (N : ℕ) (wide : 7≤N) (narrow : N≤9) :
    let j₀ := if N=7 then 5 else 2*(N-6)+2
    ∃ b C p : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p<ringChar k → 3≤Fintype.card k → ringChar k≠2 →
    ∀ (P : Pencil k N) (I : Fin 6 ↪ Fin N) (F : Poly k (N+2)),F.IsHomogeneous 3 → effective F=N+2 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (d : ℕ) (D : Poly k 2) (pos : 0<d),d≤2*(N+2) → ∀ (form : D.IsHomogeneous d),let M := EndpointOpen.ofForm D form pos
    (∀ t,M.test t → (P.matrix t).rank=6 ∧ ((P.matrix t).submatrix I I).det≠0) →
    (∀ t,M.test t → eta P t=0) → ∀ (p q : Vec k 2),M.test p → M.test q → p 0*q 1-p 1*q 0≠0 →
    j₀≤N-finrank k (curveFrequencySpace P M.test)+min (N-6) 2 →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (fun z ↦ if front (n:=N+2) z=0 then 0 else scalarPlaneAverage (freeCurveTerm P F ψ M.test M z)) C b := by
  intro j₀
  let β := (N:ℝ)-6/2+2
  obtain ⟨b,C,p,rows⟩ := freePlaneFourierRows N 6 (2*(N+2)) j₀ 2 wide
    (by dsimp [j₀];interval_cases N <;> decide) (by decide) (by decide) β 1 (by norm_num)
    (by dsimp [β];linarith)
    (by dsimp [j₀];interval_cases N <;> norm_num)
    (by dsimp [j₀,β];interval_cases N <;> norm_num)
  refine ⟨b,C,p,?_⟩
  intro k _ _ _ _ high card odd P I F hom full model d D pos cap form M chart van p q hp hq apart dim ψ nt
  apply rows k high card P I F hom full model d D pos cap form chart van p q hp hq apart dim ψ nt
  intro z a
  rw [one_mul];unfold freeCurveTerm;split_ifs
  · exact genericPair_planeBound ψ nt odd hom P model M.test M (fun t on ↦ (chart t on).1) z a
  · exact norm_zero.trans_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem fivePlane :
    ∃ b C p : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p<ringChar k → 3≤Fintype.card k →
    ∀ (P : Pencil k 7) (I : Fin 5 ↪ Fin 7) (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (d : ℕ) (D : Poly k 2) (pos : 0<d),d≤18 → ∀ (form : D.IsHomogeneous d),let M := EndpointOpen.ofForm D form pos
    (∀ t,M.test t → (P.matrix t).rank=5 ∧ ((P.matrix t).submatrix I I).det≠0) →
    (∀ t,M.test t → eta P t=0) → ∀ (p q : Vec k 2),M.test p → M.test q → p 0*q 1-p 1*q 0≠0 →
    finrank k (curveFrequencySpace P M.test)≤3 → ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (fun z ↦ if front (n:=9) z=0 then 0 else scalarPlaneAverage (freeCurveTerm P F ψ M.test M z)) C b := by
  obtain ⟨A,p₀,nn,pair⟩ := oddMaskedPairBounds 7 18
  obtain ⟨b,C,p₁,rows⟩ := freePlaneFourierRows 7 5 18 6 1 (by decide) (by decide) (by decide) (by decide)
    6 (2*A) (by positivity) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨b,C,max p₀ p₁,?_⟩
  intro k _ _ _ _ high card P I F hom full model d D pos cap form M chart van p q hp hq apart dim ψ nt
  apply rows k (by omega) card P I F hom full model d D pos cap form chart van p q hp hq apart
    (by change 6≤7-finrank k (curveFrequencySpace P M.test)+min (7-5) 2;omega) ψ nt
  let Q := residueSize k
  have one : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  intro z a;unfold freeCurveTerm;split_ifs
  swap
  · exact norm_zero.trans_le (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have est := (pair k (by omega) 5 (by decide) P I F hom model d D pos cap form chart van ψ nt z a).1
  norm_num only [Nat.cast_ofNat,show (7:ℝ)-5/2+1/2=5 by norm_num] at est
  apply est.trans
  change (Q+1)*(A*Q^(5:ℝ))≤2*A*Q^(6:ℝ)
  rw [show (6:ℝ)=5+1 by norm_num,Real.rpow_add (zero_lt_one.trans_le one),Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right (by linarith : Q+1≤2*Q) (mul_nonneg nn (Real.rpow_nonneg (zero_le_one.trans one) _))).trans_eq (by ring)

theorem remainingFree_of_final (N : ℕ) (wide : 7≤N) (narrow : N≤9) (given : finalFreeRows N) : remainingFreeRows N := by
  obtain ⟨C,b,p,base⟩ := given
  obtain ⟨d₅,A₅,p₅,five⟩ := fivePlane
  obtain ⟨d₆,A₆,p₆,six⟩ := sixPlanes N wide narrow
  let A := max C (max A₅ A₆)
  let d := max b (max d₅ d₆)
  let q := max p (max p₅ p₆)
  refine ⟨A,d,q,?_⟩
  intro k _ _ _ _ high char r f four proper line empty act lo lo' P F geo full dim model floor upper I u H pos cap enough hom nz M chart live ψ nt
  have last := base k (by dsimp [q] at high;omega) char r f four proper line empty act lo lo' P F geo full dim model floor upper I u H pos cap enough hom nz chart live ψ nt
  have field : ringChar k≤Fintype.card k := Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k))
  have lift {c e : ℕ} {T : Vec k ((N+2)+(N+2)) → ℂ} (est : fitsFifth T c e) (h : c≤A) (b' : e≤d) :=
    (est.monoConstant (by exact_mod_cast h : (c:ℝ)≤A)).enlarge b'
  refine ⟨?_,fun n r v ↦ lift (last.2 n r v) (le_max_left ..) (le_max_left ..)⟩
  intro zero van test
  obtain ⟨x,y,hx,hy,apart⟩ := independentOnFiniteOpen H hom nz enough
  have rk := (curveFrequencySpace_rank P M.test x y hx hy apart (by omega : finrank k P.commonRadical≤1)
    (fun h ↦ (by omega : False).elim) (fun t on ↦ (chart t on).1)).2 van
  rcases test with ⟨rfl,rfl⟩|rfl
  · have out := five k (by dsimp [q] at high;omega) (by omega) P I F geo.1 full model u H pos cap hom chart van x y hx hy apart
      (by change finrank k (curveFrequencySpace P M.test)≤3;omega) ψ nt
    exact lift out (by dsimp [A];omega) (by dsimp [d];omega)
  by_cases special : N=7 ∧ 4≤finrank k (curveFrequencySpace P M.test)
  · exact lift (last.1 zero van special.1 rfl special.2) (le_max_left ..) (le_max_left ..)
  have out := six k (by dsimp [q] at high;omega) (by omega) (by omega) P I F geo.1 full model u H pos cap hom chart van x y hx hy apart
    (by change (if N=7 then 5 else 2*(N-6)+2)≤N-finrank k (curveFrequencySpace P M.test)+min (N-6) 2
        split_ifs <;> omega) ψ nt
  exact lift out (by dsimp [A];omega) (by dsimp [d];omega)

theorem movingRadicals_of_lastWidth (regular : Claim.largeRegularModuloRadical) (seven : Claim.cubicSevenfolds)
    (last : finalFreeRows 7) : Claim.movingRadicals := by
  apply movingRadicals_of_freeRows regular seven (remainingFree_of_final 7 (by decide) (by decide) last)
  all_goals
    apply remainingFree_of_final _ (by decide) (by decide)
    refine ⟨0,0,0,?_⟩
    intro k _ _ _ _ _ _ r f four proper line empty act lo lo' P F geo full dim model floor upper I u H pos cap enough hom nz M chart live ψ nt
    exact ⟨fun _ _ n ↦ (by omega : False).elim,fun n ↦ (by omega : False).elim⟩

end DimensionGrowth.MovingRadical
