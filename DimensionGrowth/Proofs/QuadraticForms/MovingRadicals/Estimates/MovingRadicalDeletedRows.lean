/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayGrid
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayPointRows
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericCentre
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayRankRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreRankTwo
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundPencil
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilCommonRadicalOutput
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRowTheorem
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRegularSingularRays
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

/-! The count for pencils with moving radicals. The actual ranks on the excluded directions
determine their rows. When the permitted frequency space is full, a nonzero quadratic output
determines at most two scales at each ratio. -/
public noncomputable section
open Matrix Module MvPolynomial Finset Submodule
open scoped Classical
open DimensionGrowth.Pencil
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.MovingRadical
open MaskedRay
open RegularRadical (deletedRayGrid_support)
variable {k : Type} [Field k] [Fintype k] {N m : ℕ}

private theorem deletedCard (M : EndpointOpen k) {e : ℕ} (pos : 0<e) (div : rayDivisor M e) :
    (deletedDirections M).card≤e := by
  obtain ⟨D,hom,nz,cut⟩ := div
  let T := (hypersurface D).toFinite.toFinset
  obtain ⟨_,cap⟩ := zeroDimensional_pointCount _ (hypersurface_dimDegree (d:=0) hom nz (by omega))
  rw [idealPoints_span_form] at cap
  apply (card_le_card (t:=T) ?_).trans (by simpa only [T,←Set.ncard_eq_toFinset_card] using cap)
  intro γ bad
  apply (hypersurface D).toFinite.mem_toFinset.mpr
  change eval γ.rep D=0
  by_contra hit
  exact (mem_deletedDirections M γ).mp bad (cut _ hit)

/-- The four rows on each deleted direction, including the case of a full
permitted frequency space, for an arbitrary homogeneous endpoint divisor. -/
theorem maskedDeletedOneRows (N E : ℕ) (wide : 7≤N) :
    ∃ d C : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],3≤Fintype.card k →
    ∀ (P : Pencil k N) (F : Poly k (N+2)),F.IsHomogeneous 3 → effective F=N+2 →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      ∀ (M : EndpointOpen k),rayDivisor M E → ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 →
      ∀ γ∈deletedDirections M,3≤(P.matrix γ.rep).rank → (P.matrix γ.rep).rank<N →
        fitsFifth (fun z ↦ if front z=0 then 0 else deletedOneRay ψ F M γ (front z) (back z)) C d := by
  obtain ⟨b₀,flat⟩ := deletedRayGrid_support N
  have charts (i : Fin N) := rayFrequencySupport N i (by omega)
  choose b₁ chart using charts
  let n := N+2
  let B := max ((n+n)+1) (max b₀ (univ.sup b₁))
  let d := n+n+Fintype.card (Fin 4)*(n+n+B)+Fintype.card (Fin 4)
  let C := 2*E+11
  refine ⟨d,C,?_⟩
  intro k _ _ _ _ card P F hom full model M div ψ nt odd γ sing minRank maxRank
  let G (γ : Point k 2) (z : Vec k (n+n)) := if front z=0 then 0 else deletedOneRay ψ F M γ (front z) (back z)
  let q := γ.rep
  let A := P.matrix q
  let r := A.rank
  let W := rayFrequencySpace P q
  let e := finrank k W
  let R := radicalRestriction A (fun i ↦ eval q (P.b i))
  let twist := @decide (R≠0) (@instDecidableNot (R=0) (Classical.propDecidable _))
  have rd : e=if twist then r+1 else r := by
    by_cases zero : R=0
    · have eq : e=r := (rayFrequencySpace_finrank P q).trans (ite_eq_left zero)
      simpa [twist,zero] using eq
    · have eq : e=r+1 := (rayFrequencySpace_finrank P q).trans (ite_eq_right zero)
      simpa [twist,zero] using eq
  by_cases size : e+1≤N
  swap
  · have low := maxRank
    change r<N at low
    have nz : R≠0 := by
      intro z
      have dim : e=r := (rayFrequencySpace_finrank P q).trans (ite_eq_left z)
      omega
    have dim : e=r+1 := (rayFrequencySpace_finrank P q).trans (ite_eq_right nz)
    have width : r+1=N := by omega
    have realWidth : (r:ℝ)+1=N := by exact_mod_cast width
    have realWide : (7:ℝ)≤N := by exact_mod_cast wide
    have whole := wholeRow wide (G γ) ((N:ℝ)-r/2) C (by linarith) (fun z ↦ by
      dsimp only [G];split_ifs
      · exact norm_zero.trans_le (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      · have est := (deletedOneRay_countBounds M ψ nt odd F hom P model γ (front z) (back z)).2 nz
        exact est.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by dsimp [C];omega : 2≤C) : (2:ℝ)≤C) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    exact whole.enlarge (by dsimp [d,n];omega)
  let i : Fin N := ⟨e,by omega⟩
  obtain ⟨U,cU,dU,single⟩ := chart i k F hom W rfl
  obtain ⟨b,bq⟩ : ∃ b : Vec k N,R=0 → A *ᵥ b=fun i ↦ eval q (P.b i) := by
    by_cases zero : R=0
    · obtain ⟨b,hit⟩ := (radicalRestriction_zero_iff A ((P.sym₀.smul _).add (P.sym₁.smul _)) _).mp zero
      exact ⟨b,fun _ ↦ hit⟩
    · exact ⟨0,fun eq ↦ (zero eq).elim⟩
  have original (z : Vec k (N+2)) : eval z F=quad (P.matrix (back z)) (front z)+
      dot (fun i ↦ eval (back z) (P.b i)) (front z)+eval (back z) P.C := by
    exact (congrArg (fun x ↦ eval x F) (show Fin.append (front (n:=2) z) (back (m:=N) z)=z from Fin.append_castAdd_natAdd)).symm.trans (model _ _)
  have per := flat k card F hom P full original q γ.rep_ne_zero W le_sup_left
    (mem_sup_right (mem_span_singleton_self _)) b
  obtain ⟨S,cS,dS,free⟩ := per false
  obtain ⟨T,cT,dT,cut⟩ := per true
  let V : Fin 4 → Set (Vec (Alg k) (n+n)) := ![Set.univ,U,S,T]
  let row := singularRow N r e twist
  have budget := singularRow_budget wide minRank size twist rd
  apply fitsFifth_of_finiteSupports (n:=n) (b:=B) row V _ _ (fun j ↦ (budget j).1) (fun j ↦ (budget j).2)
  · intro j
    fin_cases j
    · let whole : Chart (Alg k) (n+n) := ⟨[],[]⟩
      exact ⟨by dsimp [B];omega,[whole],by simp [B],by simp [whole,Chart.bounded],by simp [V,whole,Chart.carrier]⟩
    · exact cU.enlarge ((le_sup (f:=b₁) (mem_univ i)).trans ((le_max_right ..).trans (le_max_right ..)))
    · exact cS.enlarge ((le_max_left ..).trans (le_max_right ..))
    · exact cT.enlarge ((le_max_left ..).trans (le_max_right ..))
  · intro j
    fin_cases j
    · exact Or.inr ⟨Nat.zero_le _,by simp [V,row,singularRow,affineDim_univ]⟩
    · exact dU
    · exact (by simpa only [Bool.false_eq_true,ite_false,add_zero] using dS : codimAtLeast S (2*(N-e)))
    · exact dT
  · intro z
    have bd := deletedOneRay_pointRow M ψ nt odd F hom P div model γ sing b bq U S T single
      (fun test ↦ by cases test;exact free;exact cut) z
    obtain ⟨j,hit,est⟩ := bd
    refine ⟨j,hit,?_⟩
    rw [show (C:ℝ)=2*(E:ℝ)+11 by dsimp [C];push_cast;ring]
    exact est

/-- The four rows on each deleted direction, including the case of a full
permitted frequency space, for an arbitrary homogeneous endpoint divisor. -/
theorem maskedDeletedRows (N E : ℕ) (wide : 7≤N) (posE : 0<E) :
    ∃ d C : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],3≤Fintype.card k →
    ∀ (P : Pencil k N) (F : Poly k (N+2)),F.IsHomogeneous 3 → effective F=N+2 →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      (∀ t : Vec k 2,t≠0 → 3≤(P.matrix t).rank ∧ (P.matrix t).rank<N) →
      ∀ (M : EndpointOpen k),rayDivisor M E → ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 →
        fitsFifth (fun z ↦ if front z=0 then 0 else deletedPart ψ F M (front z) (back z)) C d := by
  obtain ⟨d,C,one⟩ := maskedDeletedOneRows N E wide
  let n := N+2
  refine ⟨n+n+E*d,C*E,?_⟩
  intro k _ _ _ _ card P F hom full model bounds M div ψ nt odd
  have cap := deletedCard M posE div
  let G (γ : Point k 2) (z : Vec k (n+n)) := if front z=0 then 0 else deletedOneRay ψ F M γ (front z) (back z)
  have each (γ : Point k 2) (sing : γ∈deletedDirections M) : fitsFifth (G γ) C d :=
    one k card P F hom full model M div ψ nt odd γ sing (bounds γ.rep γ.rep_ne_zero).1 (bounds γ.rep γ.rep_ne_zero).2
  have total := sumRayTables (n:=n) (by dsimp [n];omega) (deletedDirections M) G (Nat.cast_nonneg C) d each
  have bound := (total.monoConstant (mul_le_mul_of_nonneg_left (show ((deletedDirections M).card:ℝ)≤E by exact_mod_cast cap)
    (Nat.cast_nonneg C))).enlarge (Nat.add_le_add_left (Nat.mul_le_mul_right d cap) (n+n))
  push_cast at bound ⊢
  convert bound using 2
  rename_i z
  by_cases gone : front (m:=n) (n:=n) z=0
  · simp [G,gone]
  · simp only [G,gone,ite_false]
    exact deletedPart_eq_raySum ψ F M _ _

end DimensionGrowth.MovingRadical
