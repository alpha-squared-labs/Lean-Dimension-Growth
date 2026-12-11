/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayPointRows
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The complete fixed-pole, zero-centre, opposite and diagonal assertion
for regular binary pencils with at least seven tangent variables. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.Pencil

private theorem groundRank {k : Type} [Field k] {m : ℕ} (P : Pencil k m)
    (minimum : ∀ x : Vec (Alg k) 2,x≠0 → 3≤(x 0 • P.M₀.map (algebraMap k (Alg k))+
      x 1 • P.M₁.map (algebraMap k (Alg k))).rank) (q : Vec k 2) (nz : q≠0) : 3≤(P.matrix q).rank := by
  let ι := algebraMap k (Alg k)
  have nonzero : extendVec ι q≠0 := fun h ↦ nz (funext fun i ↦ ι.injective (by simpa [extendVec] using congrFun h i))
  have bound := minimum (extendVec ι q) nonzero
  change 3≤((P.mapCoefficients ι).matrix (extendVec ι q)).rank at bound
  rw [matrix_map_direction,flagFrame_rank_iff_minor] at bound
  obtain ⟨a,b,minor⟩ := bound
  apply (flagFrame_rank_iff_minor _ _).mpr
  refine ⟨a,b,λ zero ↦ minor ?_⟩
  rw [show (((P.matrix q).map ι).submatrix a b).det=ι (((P.matrix q).submatrix a b).det) from (ι.map_det _).symm,zero,map_zero]

/-- One field-independent fifth-scale table on the residual lower-rank rays. -/
theorem lowRankSingularRayRows : LowRankSingularRayRows := by
  intro m hm
  obtain ⟨b₀,flat⟩ := freeRayGrid_support m
  have charts (i : Fin m) := rayFrequencySupport m i (by omega)
  choose b₁ chart using charts
  let N := (m+2)+(m+2)
  let B := max (N+1) (max b₀ (univ.sup b₁))
  refine ⟨2*m+11,N+Fintype.card (Fin 4)*(N+B)+Fintype.card (Fin 4),3,?_⟩
  intro k _ _ char P F ψ nt geo reg minimum model γ sing lower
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
  have size : d+1≤m := by
    change ¬(m+12≤3*r ∨ (m+6≤3*r ∧ R≠0) ∨ _) at lower
    by_cases zero : R=0
    · have dim : d=r := by simpa [twist,zero] using rd
      have small : 3*r<m+12 := lt_of_not_ge (fun high ↦ lower (Or.inl high))
      exact (show ∀ a b c : ℕ,7≤a → c=b → 3*b<a+12 → c+1≤a by omega) m r d hm dim small
    · have dim : d=r+1 := by simpa [twist,zero] using rd
      have small : 3*r<m+6 := lt_of_not_ge (fun high ↦ lower (Or.inr (Or.inl ⟨high,zero⟩)))
      exact (show ∀ a b c : ℕ,7≤a → c=b+1 → 3*b<a+6 → c+1≤a by omega) m r d hm dim small
  let i : Fin m := ⟨d,by omega⟩
  have nz (s : ℕ) (pos : 0<s) (small : s≤3) : (s:k)≠0 := fun zero ↦
    (small.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec k s).mp zero))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  have card : 3≤Fintype.card k := (show 3≤ringChar k by omega).trans (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨U,cU,dU,single⟩ := chart i k F geo.1 W rfl
  obtain ⟨b,bq⟩ : ∃ b : Vec k m,R=0 → A *ᵥ b=fun i ↦ eval q (P.b i) := by
    by_cases zero : R=0
    · obtain ⟨b,hit⟩ := (radicalRestriction_zero_iff A ((P.sym₀.smul _).add (P.sym₁.smul _)) _).mp zero
      exact ⟨b,fun _ ↦ hit⟩
    · exact ⟨0,fun eq ↦ (zero eq).elim⟩
  have range : A.mulVecLin.range≤W := le_sup_left
  have per := flat k card F geo.1 P reg model q γ.rep_ne_zero W range b
  obtain ⟨S,cS,dS,free⟩ := per false
  obtain ⟨T,cT,dT,cut⟩ := per true
  let V : Fin 4 → Set (Vec (Alg k) ((m+2)+(m+2))) := ![Set.univ,U,S,T]
  let row := singularRow m r d twist
  have budget := singularRow_budget hm (groundRank P minimum q γ.rep_ne_zero) size twist rd
  apply fitsFifth_of_finiteSupports (n:=m+2) (b:=B) row V _ _ (fun j ↦ (budget j).1) (fun j ↦ (budget j).2)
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
    · exact (by simpa only [Bool.false_eq_true,ite_false,add_zero] using dS : codimAtLeast S (2*(m-d)))
    · exact dT
  · have split (x : Vec k m) (t : Vec k 2) := model (Fin.append x t)
    have head (x : Vec k m) (t : Vec k 2) : front (n:=2) (Fin.append x t)=x := funext (Fin.append_left x t)
    have tail (x : Vec k m) (t : Vec k 2) : back (m:=m) (Fin.append x t)=t := funext (Fin.append_right x t)
    simp only [head,tail] at split
    exact singularRay_pointRow ψ nt (by omega) F geo.1 P reg split γ sing b bq U S T single
      (fun test ↦ by cases test; exact free; exact cut)

/-- The count for large regular binary pencils, the full `Claim.pencilRows` assertion on the
original parameter grid. -/
theorem pencilRows_proof : Claim.pencilRows := pencilRows_of_lowRankSingularRays lowRankSingularRayRows

end DimensionGrowth.Pencil
