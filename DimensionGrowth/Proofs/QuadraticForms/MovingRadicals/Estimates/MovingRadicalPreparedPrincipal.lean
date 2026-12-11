/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalActivePrincipal
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalNarrowPrincipal
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen

/-! The original number-field reduction after separating the radical
output on one ground-field chart. The remaining active contribution is
the free translated scalar at width seven and ranks four and five. -/
public noncomputable section
open Matrix Module MvPolynomial NumberField Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay RegularRadical MovingEightPair

@[expose] def pendingPrincipalRows (N : ℕ) : Prop :=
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
      fitsFifth (fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else
        genericPart ψ F M.test M.test (front z) (back z)) C b) ∧
     (N=7 → (r=4 ∨ r=5) → (∀ t,M.test t → eta P t≠0) →
      fitsFifth (fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else
        scalarPlaneAverage (freeCurveTerm P F ψ M.test M z)) C b))

private theorem removeActive (N r : ℕ) (wide : 7≤N) (four : 4≤r) (proper : r<N) (size : N≤3*r)
    (C₀ b₀ : ℕ) :
    ∃ C b p : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
    p<ringChar k → ringChar k≠2 → 3≤Fintype.card k → ∀ (P : Pencil k N) (F : Poly k (N+2)),
    F.IsHomogeneous 3 → effective F=N+2 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (I : Fin r ↪ Fin N) (u : ℕ) (E : Poly k 2) (pos : 0<u),u≤2*(N+2) → u+1≤Fintype.card k →
    ∀ (hom : E.IsHomogeneous u),E≠0 → let M := EndpointOpen.ofForm E hom pos
    (∀ t,M.test t → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) →
    finrank k P.commonRadical≤1 → (0<finrank k P.commonRadical →
      ∃ a∈P.commonRadical,∀ t,M.test t → eval t (radicalOutput P a)≠0) →
    (∀ t,M.test t → eta P t≠0) → ∀ ψ : AddChar k ℂ,ψ≠1 →
    (N=7 → (r=4 ∨ r=5) → fitsFifth (fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else
      scalarPlaneAverage (freeCurveTerm P F ψ M.test M z)) C₀ b₀) →
    fitsFifth (fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else genericPart ψ F M.test M.test (front z) (back z)) C b := by
  by_cases rest : N=7 ∧ (r=4 ∨ r=5)
  swap
  · obtain ⟨A,d,p,nn,row⟩ := activePrincipalRows N r (2*(N+2)) wide four proper size (by omega)
    refine ⟨⌈A⌉₊,d,p,?_⟩
    intro k _ _ _ _ char odd card P F hF full model I u E pos cap enough hom nz M chart line common active ψ nt _
    exact (row k char odd card P F hF full model I u E pos cap enough hom nz chart line common active ψ nt).monoConstant (Nat.le_ceil _)
  obtain ⟨A,d,nn,off⟩ := offCurve_activeRows N r four size
  obtain ⟨j,single⟩ := singleCurve_activeRows N r wide four
  refine ⟨⌈A⌉₊+4+C₀,d+j+b₀,0,?_⟩
  intro k _ _ _ _ _ odd card P F hF full model I u E pos cap enough hom nz M chart line common active ψ nt last
  obtain ⟨p,q,hp,hq,apart⟩ := independentOnFiniteOpen E hom nz enough
  have rank (t) (ok : M.test t) := (chart t ok).1
  have dim := (curveFrequencySpace_rank P M.test p q hp hq apart line (fun pos ↦ by
    obtain ⟨a,mem,on⟩ := common pos;exact ⟨a,mem,on p hp⟩) rank).1
  have both := fitsFifth_add (Nat.cast_nonneg ⌈A⌉₊) (by norm_num : (0:ℝ)≤4)
    ((off k P I F hF model M.test M chart active ψ nt odd).monoConstant (Nat.le_ceil A))
    (single k P F hF model M.test M rank active dim ψ nt odd)
  have sum := fitsFifth_add (add_nonneg (Nat.cast_nonneg ⌈A⌉₊) (by norm_num)) (Nat.cast_nonneg C₀)
    both (last rest.1 rest.2)
  push_cast
  convert sum using 1
  funext z
  by_cases zero : front (m:=N+2) (n:=N+2) z=0
  · simp [zero]
  · simp only [ite_eq_right zero];exact splitCurveTerms P F ψ M.test M z

theorem narrowPrincipal_of_pending (N : ℕ) (wide : 7≤N) (pending : pendingPrincipalRows N) : narrowPrincipalRows N := by
  obtain ⟨C,b,p,last⟩ := pending
  let B := 2*(N+2)
  let goodRank (r : ℕ) := 4≤r ∧ r<N ∧ N≤3*r
  let R := {i : Fin (N+1) // goodRank i.val}
  have per (i : R) := removeActive N i.val wide i.property.1 i.property.2.1 i.property.2.2 C b
  choose c d q act using per
  let A := max C (univ.sup c)
  let D := max b (univ.sup d)
  let T := max B (max p (univ.sup q))
  refine ⟨D,A,T,B,?_⟩
  intro k _ _ high large r f four moving small empty nonempty line lo lo' P F geo full dim model floor upper I m H minH maxH form nz chart common
  have char : ringChar k≤Fintype.card k := Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k))
  have card : 3≤Fintype.card k := by omega
  have odd : ringChar k≠2 := by omega
  let : NeZero (2:k) := ⟨fun h ↦ large.not_ge ((Nat.le_of_dvd (by decide : 0<2) ((ringChar.spec k 2).mp h)).trans (by omega))⟩
  let : NeZero (3:k) := ⟨fun h ↦ large.not_ge ((Nat.le_of_dvd (by decide : 0<3) ((ringChar.spec k 3).mp h)).trans (by omega))⟩
  obtain ⟨u,E,h₁,h₂,hom,nzE,sub,zeroOrActive⟩ := etaRefinement P I H form nz chart
  have pos : 0<u := by omega
  have cap : u≤B := by dsimp [B];omega
  have enough : u+1≤Fintype.card k := by dsimp [T] at high;omega
  let M := EndpointOpen.ofForm E hom pos
  have good (t) (ok : M.test t) := chart t (sub t ok)
  have live (pos : 0<f) : ∃ a∈P.commonRadical,∀ t,M.test t → eval t (radicalOutput P a)≠0 := by
    obtain ⟨a,ha,h⟩ := common pos;exact ⟨a,ha,fun t ht ↦ h t (sub t ht)⟩
  refine ⟨u,E,pos,cap,hom,nzE,sub,?_⟩
  intro ψ nt
  have endRows := last k (by dsimp [T] at high;omega) large r f four moving line empty nonempty lo lo' P F geo full dim
    model floor upper I u E pos cap enough hom nzE good live ψ nt
  rcases zeroOrActive with zero | active
  · have no : f=0 := by
      by_contra! posF
      obtain ⟨p,_,hp,_,_⟩ := independentOnFiniteOpen E hom nzE enough
      obtain ⟨a,mem,on⟩ := live (by omega)
      have inK : a∈(P.matrix p).mulVecLin.ker := (show P.commonRadical≤(P.matrix p).mulVecLin.ker from iInf_le _ p) mem
      have vanish := congrArg (fun L : Dual k (P.matrix p).mulVecLin.ker ↦ L ⟨a,inK⟩) (zero p hp)
      apply on p hp
      rw [RegularRadical.output_eval]
      exact vanish
    exact ((endRows.1 no zero).monoConstant (by exact_mod_cast (le_max_left C (univ.sup c)))).enlarge (le_max_left ..)
  · have near : N≤3*r := by
      by_cases z : f=0
      · have h := empty z;omega
      · have h := nonempty (by omega);omega
    let i : R := ⟨⟨r,by omega⟩,four,by change r<N;omega,near⟩
    have qi : q i≤univ.sup q := le_sup (f:=q) (mem_univ i)
    have est := act i k (by dsimp [T] at high;omega) odd card P F geo.1 full model I u E pos cap enough hom nzE good
      (dim ▸ line) (dim ▸ live) active ψ nt (fun seven pair ↦ endRows.2 seven pair active)
    exact (est.monoConstant (by exact_mod_cast ((le_sup (f:=c) (mem_univ i)).trans (le_max_right C _)))).enlarge
      ((le_sup (f:=d) (mem_univ i)).trans (le_max_right b _))

theorem movingRadicals_of_pendingPrincipal (regular : Claim.largeRegularModuloRadical) (seven : Claim.cubicSevenfolds)
    (pending : ∀ N : ℕ,7≤N → pendingPrincipalRows N) : Claim.movingRadicals :=
  movingRadicals_of_narrowPrincipal regular seven (fun N wide ↦ narrowPrincipal_of_pending N wide (pending N wide))

end DimensionGrowth.MovingRadical
