/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayPointRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSingularRayPartition
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The odd singular members in the six-variable regular-pencil count. Rank three uses the displacement
and frequency incidence spaces. Rank five admits an ambient row by the
square-root estimate on the scale sum. -/

public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixRegular
open Pencil

theorem rankThree_singularRay_rows :
    ∃ B : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],3≤Fintype.card k →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 → ∀ (F : Poly k 8),F.IsHomogeneous 3 →
    ∀ (P : Pencil k 6),P.regular →
    (∀ z,eval z F=quad (P.matrix (back (m:=6) z)) (front (n:=2) z)+
      dot (fun i ↦ eval (back (m:=6) z) (P.b i)) (front (n:=2) z)+eval (back (m:=6) z) P.C) →
    ∀ γ∈singularRays P,(P.matrix γ.rep).rank=3 → fitsFifth (n:=8) (fun z ↦ if front z=0 then 0 else
      rayPiece ψ F P γ.rep (front z) (back z)) 23 B := by
  obtain ⟨b₀,flat⟩ := freeRayGrid_support 6
  have charts (i : Fin 6) := rayFrequencySupport 6 i (by omega)
  choose b₁ chart using charts
  let N := 16
  let B := max (N+1) (max b₀ (univ.sup b₁))
  refine ⟨N+Fintype.card (Fin 4)*(N+B)+Fintype.card (Fin 4),?_⟩
  intro k _ _ _ _ card ψ nt odd F hom P reg model γ sing rank
  let q := γ.rep
  let A := P.matrix q
  let r := A.rank
  let W := rayFrequencySpace P q
  let d := finrank k W
  let R := radicalRestriction A (fun i ↦ eval q (P.b i))
  let twist := decide (R≠0)
  have rd : d=if twist then r+1 else r := by
    have eq := rayFrequencySpace_finrank P q
    change d=(if R=0 then r else r+1) at eq
    by_cases zero : R=0 <;> simpa [twist,zero] using eq
  have rr : r=3 := rank
  have size : d+1≤6 := by cases e : twist <;> simp [e,rr] at rd <;> omega
  let i : Fin 6 := ⟨d,by omega⟩
  obtain ⟨U,cU,dU,single⟩ := chart i k F hom W rfl
  obtain ⟨b,bq⟩ : ∃ b : Vec k 6,R=0 → A *ᵥ b=fun i ↦ eval q (P.b i) := by
    by_cases zero : R=0
    · obtain ⟨b,hit⟩ := (radicalRestriction_zero_iff A ((P.sym₀.smul _).add (P.sym₁.smul _)) _).mp zero
      exact ⟨b,fun _ ↦ hit⟩
    · exact ⟨0,fun eq ↦ (zero eq).elim⟩
  have range : A.mulVecLin.range≤W := le_sup_left
  have per := flat k card F hom P reg model q γ.rep_ne_zero W range b
  obtain ⟨S,cS,dS,free⟩ := per false
  obtain ⟨T,cT,dT,cut⟩ := per true
  let V : Fin 4 → Set (Vec (Alg k) 16) := ![Set.univ,U,S,T]
  let row := singularRow 6 r d twist
  have budget (j : Fin 4) : 6*(row j).1-(row j).2≤5*(8:ℝ)-16 ∧ (row j).2≤16 := by
    cases e : twist <;> have dim := rd <;> simp only [e,Bool.false_eq_true,ite_false,ite_true,rr] at dim
    all_goals fin_cases j <;> norm_num [row,singularRow,e,rr,dim,show Odd 3 by decide]
  apply fitsFifth_of_finiteSupports (n:=8) (b:=B) row V _ _ (fun j ↦ (budget j).1) (fun j ↦ (budget j).2)
  · intro j
    fin_cases j
    · let whole : Chart (Alg k) N := ⟨[],[]⟩
      exact ⟨by dsimp [B]; omega,[whole],by simp [B],by simp [whole,Chart.bounded],by simp [V,whole,Chart.carrier]⟩
    · exact cU.enlarge ((le_sup (f:=b₁) (mem_univ i)).trans ((le_max_right ..).trans (le_max_right ..)))
    · exact cS.enlarge ((le_max_left ..).trans (le_max_right ..))
    · exact cT.enlarge ((le_max_left ..).trans (le_max_right ..))
  · intro j
    fin_cases j
    · exact Or.inr ⟨Nat.zero_le _,by simp [V,row,singularRow,affineDim_univ]⟩
    · exact dU
    · exact (by simpa only [Bool.false_eq_true,ite_false,add_zero] using dS : codimAtLeast S (2*(6-d)))
    · exact dT
  · have split (x : Vec k 6) (t : Vec k 2) := model (Fin.append x t)
    have head (x : Vec k 6) (t : Vec k 2) : front (n:=2) (Fin.append x t)=x := funext (Fin.append_left x t)
    have tail (x : Vec k 6) (t : Vec k 2) : back (m:=6) (Fin.append x t)=t := funext (Fin.append_right x t)
    simp only [head,tail] at split
    intro z
    obtain ⟨j,hj,bd⟩ := singularRay_pointRow ψ nt odd F hom P reg split γ sing b bq U S T single
      (fun test ↦ by cases test; exact free; exact cut) z
    refine ⟨j,hj,?_⟩
    norm_num only [Nat.cast_ofNat,show 2*(6:ℝ)+11=23 by norm_num] at bd
    exact bd

/-- Rank five has an odd scale sum. At ranks at least six the elementary
count suffices. Thus every higher-rank ray costs O(q⁴) everywhere. -/
theorem high_singularRay_rows {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (F : Poly k 8) (hom : F.IsHomogeneous 3)
    (P : Pencil k 6) (reg : P.regular) (model : ∀ x t,eval (Fin.append x t) F=
      quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (γ : Point k 2) (sing : γ∈SixRegular.singularRays P) (rank : 5≤(P.matrix γ.rep).rank) :
    fitsFifth (n:=8) (fun z ↦ if front z=0 then 0 else SixRegular.rayPiece ψ F P γ.rep (front z) (back z)) 23 16 := by
  let row : ℝ × ℕ := (4,0)
  let whole : Chart (Alg k) 16 := ⟨[],[]⟩
  refine ⟨[row],by decide,?_,fun _ ↦ Set.univ,?_,?_⟩
  · intro a mem
    obtain rfl : a=row := by simpa using mem
    norm_num [row]
  · intro a mem
    obtain rfl : a=row := by simpa using mem
    exact ⟨⟨le_rfl,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩,
      Or.inr ⟨by decide,by simp [row,affineDim_univ]⟩⟩
  intro z
  refine ⟨row,by simp,Set.mem_univ _,?_⟩
  let h := front (n:=8) z
  let w := back (m:=8) z
  let Q := residueSize k
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have q1 : 1≤Q := by change (1:ℝ)≤Fintype.card k; exact_mod_cast Fintype.card_pos (α:=k)
  change ‖if h=0 then 0 else SixRegular.rayPiece ψ F P γ.rep h w‖≤23*Q^(4:ℝ)
  split_ifs
  · rw [norm_zero]; positivity
  let r := (P.matrix γ.rep).rank
  let e := (6:ℝ)-(r:ℝ)/2
  obtain ⟨_,_,_,_,save,crude⟩ := Pencil.singularRow_powerBounds 6 Q e q1
  norm_num only [Nat.cast_ofNat,show 2*(6:ℝ)+11=23 by norm_num] at save crude
  by_cases five : r=5
  · have parity : Odd (P.matrix γ.rep).rank := by change Odd r; rw [five]; decide
    have bound := Pencil.rayPiece_oddBound ψ nt odd F hom P reg model γ sing parity h w
    have exp : e+1/2=4 := by dsimp only [e]; rw [five]; norm_num
    rw [exp] at save
    apply bound.trans (_root_.le_trans _ save)
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg pos.le _)
    push_cast; linarith
  · have six : (6:ℝ)≤r := by exact_mod_cast (show 6≤r by omega)
    have bound := (Pencil.rayPiece_countBounds ψ nt odd F hom P model γ.rep γ.rep_ne_zero h w).1
    apply bound.trans (crude.trans _)
    have ex : e+1≤4 := by dsimp only [e]; linarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1 ex) (by norm_num)

end DimensionGrowth.SixRegular
