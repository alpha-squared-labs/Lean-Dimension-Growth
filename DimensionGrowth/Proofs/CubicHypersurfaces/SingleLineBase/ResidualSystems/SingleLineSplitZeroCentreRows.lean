/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineFreeScalarSupport
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import all DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RationalPlaneZeroCentreFifth

/-! Four fixed rows of the original zero-centre scalar term, for both
possible restrictions of the residual cubic to the split base line. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.RationalPlaneZeroCentre

def splitCentreRow (f : ℕ) : Fin 4 → ℝ × ℕ := ![(0,0),((f:ℝ)+1/2,f-1),(f,f+1),((f:ℝ)+1,f+2)]

theorem split_zeroCentreRows (f : ℕ) (pos : 1≤f) :
    ∃ B,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k (f+4)) (_hom : F.IsHomogeneous 3) (s : Vec k (f+4) ≃ₗ[k] (Vec k f × Vec k 4))
      (j : Vec k 4 ≃ₗ[k] (Vec k 2 × Vec k 2)) (M : NormalForms k 4 f),
      (∀ a x,eval (s.symm (a,x)) F=dot a (M.mapValue x)+eval x M.residual) →
      (∀ y,M.mapValue y=0 ↔ (j y).2=0) → ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠3 → 3<Fintype.card k →
        rows (fun z : Vec k ((f+4)+(f+4)) ↦ scalarPiece ψ F {x | M.mapValue (s x).2≠0}
          (fun _ x b r ↦ b*r*(b+r)≠0 ∧ M.mapValue (s (x+(r/(b+r)) • front z)).2=0) (front z) (back z))
          (finiteSupportTable (splitCentreRow f)) B 2 := by
  obtain ⟨a,free⟩ := freeScalarSupport f pos
  obtain ⟨b,flat⟩ := jointSupports f
  let n := f+4
  let N := n+n
  let c := N+a+b+1
  refine ⟨N+Fintype.card (Fin 4)*(N+c)+Fintype.card (Fin 4),?_⟩
  intro k _ _ _ _ F hom s j M form base ψ nt p3 size
  let e := splitBaseFrame s j
  let P := residualRestriction M j
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have restriction := splitPlaneShape F s j M form base
  obtain ⟨V,vc,vd,matchFree⟩ := free k F hom s
  obtain ⟨S,T,sc,sd,tc,td,matchFlat⟩ := flat k F hom e
  let U : Fin 4 → Set (Vec (Alg k) N) := ![Set.univ,V,S,T]
  apply rows_of_finiteSupports (b:=c) (splitCentreRow f) U _ 2
  · intro i;fin_cases i <;> simp [splitCentreRow] <;> omega
  · intro i;fin_cases i
    · let all : Chart (Alg k) N := ⟨[],[]⟩
      exact ⟨by dsimp [c];omega,[all],by simp [c],by simp [all,Chart.bounded],by simp [U,all,Chart.carrier]⟩
    · exact vc.enlarge (by dsimp [c];omega)
    · exact sc.enlarge (by dsimp [c];omega)
    · exact tc.enlarge (by dsimp [c];omega)
  · intro i;fin_cases i
    · exact Or.inr ⟨Nat.zero_le _,by simp [U,splitCentreRow,affineDim_univ]⟩
    · exact vd
    · exact sd
    · exact td
  intro z
  let h : Vec k n := front z
  let l : Vec k n := back z
  rw [split_piece F s j M base]
  have zero (hh : piece F e ψ h l=0) : ∃ i,geomGrid (U i) z ∧
      ‖piece F e ψ h l‖≤2*q^(splitCentreRow f i).1 := by
    refine ⟨0,Set.mem_univ _,?_⟩
    rw [hh,norm_zero];exact mul_nonneg (by norm_num) (Real.rpow_nonneg qp.le _)
  by_cases on : (e h).2=0
  · exact zero (inside_eq_zero F e ψ h l on)
  have active : M.mapValue (s h).2≠0 := fun bad ↦ on ((base _).mp bad)
  have first : front (m:=f) (n:=2) (normalCovector e (gradientAt F h))≠0 := by
    rw [show e=splitBaseFrame s j from rfl,splitBase_normal,split_freeGradient F hom s M form];exact active
  have join : Fin.append h l=z := Fin.append_castAdd_natAdd
  by_cases nz : P=0
  swap
  · obtain ⟨absent,amp⟩ := binary_halfPower F hom e P (homogeneous_linearPullback _ M.cubic) nz restriction h l on first ψ nt p3 size
    rcases (binaryScalars e F h l).eq_empty_or_nonempty with em | ⟨u,hu⟩
    · exact zero (absent em)
    have coeff : normalCovector s (l+u • gradientAt F h)=0 :=
      (splitBase_normal s j _).symm.trans (Finset.mem_filter.mp hu).2.2
    refine ⟨1,join ▸ matchFree h l u coeff,?_⟩
    change ‖piece F e ψ h l‖≤2*q^((f:ℝ)+1/2)
    rw [Real.rpow_add qp,Real.rpow_natCast,←Real.sqrt_eq_rpow]
    exact amp.trans_eq (mul_assoc ..)
  have vanish (x : Vec k n) (hx : (e x).2=0) : eval x F=0 := by
    have b := restriction (e x).1
    change eval (e.symm ((e x).1,0)) F=eval _ P at b
    rw [←hx,Prod.mk.eta,e.symm_apply_apply,nz,map_zero] at b
    exact b
  have transverse : normalCovector e (gradientAt F h)≠0 := fun eq ↦ first (by rw [eq];rfl)
  obtain ⟨absent,cap,save⟩ := original_bounds F hom e vanish h l on transverse ψ nt (by omega)
  rcases (scalarSet F e h l).eq_empty_or_nonempty with em | ⟨u,hu⟩
  · exact zero (absent em)
  have hit (r : k) (hr : r∈scalarSet F e h l) := matchFlat h l r (Finset.mem_filter.mp hr).2.2
  by_cases off : ∀ r∈scalarSet F e h l,dot l h+2*r*eval h F≠0
  · refine ⟨2,join ▸ (hit u hu).1,?_⟩
    change ‖piece F e ψ h l‖≤2*q^(f:ℝ)
    rw [Real.rpow_natCast];simpa only [Nat.add_sub_cancel] using save off
  push Not at off
  obtain ⟨r,hr,eq⟩ := off
  refine ⟨3,join ▸ (hit r hr).2 eq,?_⟩
  change ‖piece F e ψ h l‖≤2*q^((f:ℝ)+1)
  rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add,Real.rpow_natCast]
  have bound : ‖piece F e ψ h l‖≤q^(f+1) := by simpa only [show f+2-1=f+1 by omega] using cap
  exact bound.trans (le_mul_of_one_le_left (pow_nonneg qp.le _) (by norm_num))

end DimensionGrowth.RationalPlaneZeroCentre
