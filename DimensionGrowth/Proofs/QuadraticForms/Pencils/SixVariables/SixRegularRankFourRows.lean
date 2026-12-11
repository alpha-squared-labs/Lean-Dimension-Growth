/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRankFourGrid
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSingularRayPartition
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayPointRows
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports

/-! The complete rank-four singular ray, with the quadratic frequency
test on the locus where both scales are free. -/
public noncomputable section
open Matrix MvPolynomial Finset Module
open scoped Classical
namespace DimensionGrowth.SixRegular

/-- The three rows keep the original shift and frequency. On the fully
free stratum the last row uses both frequency tests before fixing U. -/
theorem rankFour_singularRay_rows :
    ∃ B : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],3≤Fintype.card k →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 → ∀ (F : Poly k 8),F.IsHomogeneous 3 →
    ∀ (P : Pencil k 6),P.regular →
    (∀ z,eval z F=quad (P.matrix (back (m:=6) z)) (front (n:=2) z)+
      dot (fun i ↦ eval (back (m:=6) z) (P.b i)) (front (n:=2) z)+eval (back (m:=6) z) P.C) →
    ∀ γ∈singularRays P,(P.matrix γ.rep).rank=4 → fitsFifth (n:=8) (fun z ↦ if front z=0 then 0 else
      rayPiece ψ F P γ.rep (front z) (back z)) 23 B := by
  obtain ⟨b₀,flat⟩ := Pencil.freeRayGrid_support 6
  let B := max (16+28+291+28*291) b₀
  refine ⟨16+Fintype.card (Fin 3)*(16+B)+Fintype.card (Fin 3),?_⟩
  intro k _ _ _ _ card ψ nt odd F hom P reg model γ sing rank
  let q := γ.rep
  let A := P.matrix q
  let W := A.mulVecLin.range
  let Q := residueSize k
  have qp : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have q1 : 1≤Q := by change (1:ℝ)≤Fintype.card k; exact_mod_cast Fintype.card_pos (α:=k)
  have exponent : (6:ℝ)-(A.rank:ℝ)/2=4 := by rw [show A.rank=4 from rank]; norm_num
  have split (x : Vec k 6) (t : Vec k 2) := model (Fin.append x t)
  have head (x : Vec k 6) (t : Vec k 2) : front (n:=2) (Fin.append x t)=x := funext (Fin.append_left x t)
  have tail (x : Vec k 6) (t : Vec k 2) : back (m:=6) (Fin.append x t)=t := funext (Fin.append_right x t)
  simp only [head,tail] at split
  let R := Pencil.radicalRestriction A (fun i ↦ eval q (P.b i))
  obtain ⟨b,liftB⟩ : ∃ b,R=0 → A *ᵥ b=fun i ↦ eval q (P.b i) := by
    by_cases hb : R=0
    · obtain ⟨b,eq⟩ := (Pencil.radicalRestriction_zero_iff A ((P.sym₀.smul _).add (P.sym₁.smul _)) _).mp hb
      exact ⟨b,fun _ ↦ eq⟩
    · exact ⟨0,fun eq ↦ (hb eq).elim⟩
  obtain ⟨S,cS,dS,free⟩ := flat k card F hom P reg model q γ.rep_ne_zero W le_rfl b false
  obtain ⟨T,cT,dT,full⟩ := flatRankFour_grid card F hom P reg model q γ.rep_ne_zero rank b
  let rows : Fin 3 → ℝ × ℕ := ![(4,0),(9/2,4),(5,6)]
  let sets : Fin 3 → Set (Vec (Alg k) 16) := ![Set.univ,S,T]
  apply fitsFifth_of_finiteSupports (b:=B) rows sets
  · intro i; fin_cases i <;> norm_num [rows]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · let whole : Chart (Alg k) 16 := ⟨[],[]⟩
      exact ⟨by dsimp [B]; omega,[whole],by simp [B],by simp [whole,Chart.bounded],by simp [whole,sets,Chart.carrier]⟩
    · exact cS.enlarge (le_max_right ..)
    · exact cT.enlarge (by dsimp [B]; omega)
  · intro i; fin_cases i
    · exact Or.inr ⟨by decide,by simp [sets,rows,affineDim_univ]⟩
    · change codimAtLeast S 4
      simpa [W,finrank_range_mulVecLin,show A.rank=4 from rank] using dS
    · exact dT
  intro z
  let h := front (n:=8) z
  let w := back (m:=8) z
  let D := front (n:=2) (gradientAt F h)
  let v := front (n:=2) w
  let Z := rayPiece ψ F P q h w
  have pair : Fin.append h w=z := Fin.append_castAdd_natAdd
  by_cases hd : h=0
  · refine ⟨0,Set.mem_univ _,?_⟩
    change ‖if h=0 then 0 else Z‖≤23*Q^(4:ℝ)
    rw [ite_eq_left hd,norm_zero]; positivity
  simp only [show front z=h from rfl,hd,ite_false]
  have small (bound : ‖Z‖≤2*Q^(4:ℝ)) : ‖Z‖≤23*Q^(4:ℝ) :=
    bound.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg qp.le _))
  by_cases zero : Z=0
  · exact ⟨0,Set.mem_univ _,small (by rw [zero,norm_zero]; positivity)⟩
  by_cases active : R≠0
  · have bd := (Pencil.rayPiece_countBounds ψ nt odd F hom P split q γ.rep_ne_zero h w).2 active
    change ‖Z‖≤2*Q^((6:ℝ)-A.rank/2) at bd
    rw [exponent] at bd
    exact ⟨0,Set.mem_univ _,small bd⟩
  have bq := liftB (not_ne_iff.mp active)
  have space : Pencil.rayFrequencySpace P q=W :=
    sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨b,bq⟩)
  by_cases grad : D∈W
  · have apart : q 0*h 7-q 1*h 6≠0 := fun eq ↦ zero (singularRay_parallel_zero ψ F P γ sing h w eq)
    obtain ⟨u,hit⟩ : ∃ u : k,Pencil.fixedRaySum ψ F P q h w u≠0 := by
      by_contra! none
      apply zero
      rw [show Z=_ from Pencil.rayPiece_eq_fixed ψ F hom P q γ.rep_ne_zero h w]
      simp [none]
    have mem := Pencil.fixedRay_mem_frequencySpace ψ nt odd F P split q h w u hit
    rw [space] at mem
    have vx : v∈W := by simpa [D,v] using W.sub_mem mem (W.smul_mem u grad)
    obtain ⟨d,gd⟩ := grad
    obtain ⟨y,vy⟩ := vx
    have bounds := rankFour_freeRay_piece ψ nt odd F hom P reg split q h w apart rank b y d bq vy gd
    by_cases extra : dot (back (m:=6) w) q-dot b v/2≠0 ∨ quad A y≠0
    · refine ⟨1,pair ▸ free h w apart ⟨d,gd⟩ ((Pencil.mem_freeRayFrequencySpace W q b false w).mpr ⟨⟨y,vy⟩,by simp⟩),?_⟩
      apply (bounds.2 extra).trans
      change Q^4*(20+3*Real.sqrt Q)≤23*Q^(9/2:ℝ)
      rw [show (9/2:ℝ)=4+1/2 by norm_num,Real.rpow_add qp,Real.rpow_ofNat,←Real.sqrt_eq_rpow]
      nlinarith [mul_nonneg (pow_nonneg qp.le 4) (sub_nonneg.mpr (Real.one_le_sqrt.mpr q1))]
    · push Not at extra
      exact ⟨2,pair ▸ full h w d y apart gd vy extra.2 extra.1,
        bounds.1.trans (by change Q^5≤23*Q^(5:ℝ); rw [Real.rpow_ofNat]; nlinarith [pow_nonneg qp.le 5])⟩
  · have out : D∉Pencil.rayFrequencySpace P q := space ▸ grad
    have bound := (Pencil.rayPiece_oneScalar ψ nt odd F hom P split q γ.rep_ne_zero h w out).1
    change ‖Z‖≤Q^((6:ℝ)-A.rank/2) at bound
    rw [exponent] at bound
    exact ⟨0,Set.mem_univ _,small (bound.trans (le_mul_of_one_le_left (Real.rpow_nonneg qp.le _) (by norm_num)))⟩

end DimensionGrowth.SixRegular
