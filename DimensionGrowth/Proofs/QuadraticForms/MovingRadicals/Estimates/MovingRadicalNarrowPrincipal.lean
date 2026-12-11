/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalPrincipalReduction
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericRankRows

/-! The remaining generic centres have at most one common radical coordinate and lie outside the uniform high-rank ranges. -/
public noncomputable section
open Module Matrix MvPolynomial NumberField Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open RegularRadical MovingEightPair

@[expose] def narrowPrincipalRows (N : ℕ) : Prop :=
  ∃ b C p e : ℕ,∀ (k : Type) [Field k] [Fintype k],p<ringChar k → N<ringChar k →
    ∀ (r f : ℕ),4≤r → r+f<N → f≤3 → (f=0 → 5≤r ∧ N+8≤3*r) → (0<f → N+2≤3*r) →
    f≤1 → 3*r<N+18 → (0<f → 3*r<N+12) →
    ∀ (P : Pencil k N) (F : Poly k (N+2)),geoForm 3 F → effective F=N+2 → finrank k P.commonRadical=f →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      (∀ t : Vec (Alg k) 2,t≠0 → 3≤(geometricMember P t).rank) →
      (∀ t : Vec (Alg k) 2,(geometricMember P t).rank≤r) →
    ∀ (I : Fin r ↪ Fin N) (d : ℕ) (D : Poly k 2),r≤d → d≤r+2 → D.IsHomogeneous d → D≠0 →
      (∀ t,eval t D≠0 → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) →
      (0<f → ∃ a∈P.commonRadical,∀ t,eval t D≠0 → eval t (radicalOutput P a)≠0) →
      ∃ (u : ℕ) (E : Poly k 2),0<u ∧ u≤e ∧ E.IsHomogeneous u ∧ E≠0 ∧
        (∀ t,eval t E≠0 → eval t D≠0) ∧ ∀ ψ : AddChar k ℂ,ψ≠1 →
          fitsFifth (fun z ↦ if front z=0 then 0 else genericPart ψ F (fun t ↦ eval t E≠0) (fun t ↦ eval t E≠0) (front z) (back z)) C b

private theorem rankConstants (N : ℕ) : ∃ d C : ℕ,∀ (r : ℕ),r≤N → 4≤r → N≤3*r →
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ),
    ψ≠1 → ringChar k≠2 → ∀ (F : Poly k (N+2)),F.IsHomogeneous 3 → effective F=N+2 →
    ∀ (P : Pencil k N), (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+
      dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (mask keep : Vec k 2 → Prop) (I : Fin r ↪ Fin N),
      (∀ t,keep t → (P.matrix t).rank=r) → (∀ t,keep t → ((P.matrix t).submatrix I I).det≠0) →
      2≤finrank k P.commonRadical → (∀ t,keep t → ∃ a∈P.commonRadical,eval t (radicalOutput P a)≠0) →
      fitsFifth (fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else genericPart ψ F mask keep (front z) (back z)) C d := by
  let good (r : ℕ) := 4≤r ∧ N≤3*r
  let R := {i : Fin (N+1) // good i}
  have per (i : R) := twoCommonOutputRows N i.val.val i.property.1 i.property.2
  choose c b nn rows using per
  let A (i : R) := ⌈c i⌉₊
  refine ⟨univ.sup b,univ.sup A,?_⟩
  intro r le four size k _ _ _ _ ψ nt odd F hom full P model mask keep I rank minor two active
  let i : R := ⟨⟨r,by omega⟩,four,size⟩
  have out := rows i k ψ nt odd F hom full P model mask keep I rank minor two active
  apply (out.monoConstant _).enlarge (le_sup (f:=b) (mem_univ i))
  exact (Nat.le_ceil _).trans (by exact_mod_cast (le_sup (f:=A) (mem_univ i)))

theorem principalRows_of_narrow (N : ℕ) (wide : 7≤N) (narrow : narrowPrincipalRows N) : principalCentreRows N := by
  obtain ⟨b,C,p,e,low⟩ := narrow
  obtain ⟨d,A,more⟩ := rankConstants N
  let B := max b (max d ((N+2)+(N+2)))
  let D := max C (max A 4)
  refine ⟨B,D,p,max e (N+2),?_⟩
  intro k _ _ char high r f four moving small empty active P F geo full dim model floor upper I t H lo hi hom nonzero chart live
  have nz (s : ℕ) (pos : 0 < s) (cap : s≤3) : (s:k)≠0 := fun z ↦ (show s < ringChar k by omega).not_ge
    (Nat.le_of_dvd pos ((ringChar.spec k s).mp z))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  let keep (t : Vec k 2) := eval t H≠0
  have rank (t) (on : keep t) := (chart t on).1
  have minor (t) (on : keep t) := (chart t on).2
  have out (pos : 0<f) (t) (on : keep t) : ∃ a∈P.commonRadical,eval t (radicalOutput P a)≠0 := by
    obtain ⟨a,ha,ok⟩ := live pos
    exact ⟨a,ha,ok t on⟩
  have bound : t≤max e (N+2) := hi.trans ((show r+2≤N+2 by omega).trans (le_max_right ..))
  by_cases two : 2≤f
  · refine ⟨t,H,by omega,bound,hom,nonzero,fun _ h ↦ h,?_⟩
    intro ψ nt
    have est := more r (by omega) four (by have := active (by omega);omega) k ψ nt (by omega) F geo.1 full
      P model keep keep I rank minor (dim ▸ two) (out (by omega))
    exact (est.monoConstant (by exact_mod_cast (show A≤D by dsimp [D];omega))).enlarge (by dsimp [B];omega)
  by_cases large : N+18≤3*r ∨ (0<f ∧ N+12≤3*r)
  · refine ⟨t,H,by omega,bound,hom,nonzero,fun _ h ↦ h,?_⟩
    intro ψ nt
    have est := genericRankRows wide ψ nt (by omega) geo.1 full P model keep keep rank (dim ▸ out)
      (by rw [dim];rcases large with x|x;exact Or.inl x;exact Or.inr (Or.inl x))
    exact (est.monoConstant (by exact_mod_cast (show 4≤D by dsimp [D];omega))).enlarge (by dsimp [B];omega)
  obtain ⟨u,E,pos,cap,degree,nzE,sub,est⟩ := low k char high r f four moving small empty active
    (by omega) (by omega) (by omega) P F geo full dim model floor upper I t H lo hi hom nonzero chart live
  refine ⟨u,E,pos,cap.trans (le_max_left ..),degree,nzE,sub,fun ψ nt ↦ ?_⟩
  exact ((est ψ nt).monoConstant (by exact_mod_cast (le_max_left C (max A 4)))).enlarge (le_max_left ..)

theorem movingRadicals_of_narrowPrincipal (regular : Claim.largeRegularModuloRadical) (seven : Claim.cubicSevenfolds)
    (rows : ∀ N : ℕ,7≤N → narrowPrincipalRows N) : Claim.movingRadicals :=
  movingRadicals_of_principal regular seven (fun N h ↦ principalRows_of_narrow N h (rows N h))

end DimensionGrowth.MovingRadical
