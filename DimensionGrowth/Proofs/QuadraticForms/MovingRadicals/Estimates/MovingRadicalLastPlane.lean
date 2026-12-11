/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalLastWidth
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalActiveFreeFourier

/-! The remaining normal plane has width seven, tangent rank six,
vanishing radical output and generic kernel span of dimension two or three. -/
public noncomputable section
open Matrix Module MvPolynomial NumberField Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay RegularRadical MovingEightPair

@[expose] def lastPlaneRows : Prop :=
  let N := 7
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
    f=0 → (∀ t,M.test t → eta P t=0) → r=6 → 4≤finrank k (curveFrequencySpace P M.test) →
    fitsFifth (fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else
      scalarPlaneAverage (freeCurveTerm P F ψ M.test M z)) C b

private theorem activeSmall (r : ℕ) (small : r=4 ∨ r=5) :
    ∃ b C p : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p<ringChar k → 3≤Fintype.card k →
    ∀ (P : Pencil k 7) (I : Fin r ↪ Fin 7) (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (d : ℕ) (D : Poly k 2) (pos : 0<d),d≤18 → ∀ (form : D.IsHomogeneous d),let M := EndpointOpen.ofForm D form pos
    (∀ t,M.test t → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) →
    (∀ t,M.test t → eta P t≠0) → ∀ (p q : Vec k 2),M.test p → M.test q → p 0*q 1-p 1*q 0≠0 →
    finrank k (curveFrequencySpace P M.test)+7≤2*(r+1) → ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (fun z ↦ if front (n:=9) z=0 then 0 else scalarPlaneAverage (freeCurveTerm P F ψ M.test M z)) C b := by
  let j := if r=4 then 6 else 3
  let β : ℝ := 7-(r:ℝ)/2+1
  obtain ⟨b,C,p,rows⟩ := activeFreeFourierRows 7 r 18 j (by decide) (by dsimp [j];split_ifs <;> decide)
    β 4 (by norm_num) (by dsimp [β];norm_num)
    (by rcases small with rfl|rfl <;> norm_num [j]) (by rcases small with rfl|rfl <;> norm_num [j,β])
  refine ⟨b,C,max p 2,?_⟩
  intro k _ _ _ _ high card P I F hom full model d D pos cap form M chart active x y hx hy apart dim ψ nt
  apply rows k (by omega) card P I F hom full model d D pos cap form chart active x y hx hy apart
    (by change (if r=4 then 6 else 3)≤7-finrank k (curveFrequencySpace P M.test)+min (7-(r+1)) 2;split_ifs <;> omega) ψ nt
  intro z a;unfold freeCurveTerm;split_ifs
  · exact genericPair_activeBound ψ nt (by omega) hom P model M.test M (fun t on ↦ (chart t on).1) active z a
  · exact norm_zero.trans_le (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem finalFree_of_lastPlane (given : lastPlaneRows) : finalFreeRows 7 := by
  obtain ⟨C,b,p,base⟩ := given
  obtain ⟨b₄,C₄,p₄,four⟩ := activeSmall 4 (Or.inl rfl)
  obtain ⟨b₅,C₅,p₅,five⟩ := activeSmall 5 (Or.inr rfl)
  let d := max b (max b₄ b₅)
  let A := max C (max C₄ C₅)
  let q := max p (max p₄ p₅)
  refine ⟨A,d,q,?_⟩
  intro k _ _ _ _ high char r f four' proper line empty act lo lo' P F geo full dim model floor upper I u H pos cap enough hom nz M chart live ψ nt
  have lift {c e : ℕ} {T : Vec k (9+9) → ℂ} (est : fitsFifth T c e) (h : c≤A) (b' : e≤d) :=
    (est.monoConstant (by exact_mod_cast h : (c:ℝ)≤A)).enlarge b'
  refine ⟨fun zero van _ six rk ↦ lift (base k (by dsimp [q] at high;omega) char r f four' proper line empty act lo lo' P F geo full dim model floor upper I u H pos cap enough hom nz chart live ψ nt zero van six rk) (le_max_left ..) (le_max_left ..),?_⟩
  intro _ small active
  obtain ⟨x,y,hx,hy,apart⟩ := independentOnFiniteOpen H hom nz enough
  have field : ringChar k≤Fintype.card k := Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k))
  have rk := (curveFrequencySpace_rank P M.test x y hx hy apart (by omega : finrank k P.commonRadical≤1) (fun nontriv ↦ by
    obtain ⟨a,ha,on⟩ := live (by omega)
    exact ⟨a,ha,on x hx⟩) (fun t on ↦ (chart t on).1)).1
  rcases small with rfl|rfl
  · exact lift (four k (by dsimp [q] at high;omega) (by omega) P I F geo.1 full model u H pos cap hom chart active x y hx hy apart rk ψ nt)
      (by dsimp [A];omega) (by dsimp [d];omega)
  · exact lift (five k (by dsimp [q] at high;omega) (by omega) P I F geo.1 full model u H pos cap hom chart active x y hx hy apart rk ψ nt)
      (by dsimp [A];omega) (by dsimp [d];omega)

theorem movingRadicals_of_lastPlane (regular : Claim.largeRegularModuloRadical) (seven : Claim.cubicSevenfolds)
    (last : lastPlaneRows) : Claim.movingRadicals := movingRadicals_of_lastWidth regular seven (finalFree_of_lastPlane last)

end DimensionGrowth.MovingRadical
