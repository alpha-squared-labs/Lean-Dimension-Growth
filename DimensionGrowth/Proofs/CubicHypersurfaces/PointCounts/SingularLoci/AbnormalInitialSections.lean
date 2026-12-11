/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.InitialSectionCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import Mathlib.Algebra.MvPolynomial.Funext

/-! The remaining exceptional-point estimates for the two initial short sections.
The two actual initial sections are taken in the same minimum frame.
Their normal singular loci have already been counted in original height. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def abnormalInitialPoints {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (l : ℕ) (B R : ℝ) : Set (Point K n) :=
  {p ∈ atHeight (hypersurface F) B | ∃ V : Submodule K (Vec K n),
    finrank K V = l ∧ planeHeight V ≤ R ∧ p.rep ∈ V ∧ ¬normalInitialSection F V l}

def abnormalInitialEstimate (K : Type) [Field K] [NumberField K] (m k l : ℕ) (η : ℝ) : Prop :=
  ∀ A ≥ (1:ℝ), ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)) (B : ℝ), geoForm 3 F → ¬singularCodim F 1 →
    6 ≤ effective F → 2 ≤ B →
    CardBound (abnormalInitialPoints F l B (A*B^((k:ℝ)/m))) (C*B^((m:ℝ)-1+η))

theorem normalInitial_ambient {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (geo : geoForm 3 F) (normal : ¬singularCodim F 1) : normalInitialSection F ⊤ n := by
  obtain ⟨c,pos,h⟩ := cubic_singularCodim_exists geo
  have ne : c ≠ 1 := fun eq ↦ normal (eq ▸ h)
  obtain ⟨e,dim,eq⟩ := h
  let L := LinearMap.id (R := K) (M := Vec K n)
  have pull : linearPullback L F = F := MvPolynomial.funext fun x ↦ eval_linearPullback L x F
  exact ⟨L,Function.injective_id,LinearMap.range_id,pull.symm ▸ geo,
    pull.symm ▸ Or.inr ⟨e,dim,by omega⟩⟩

theorem abnormalInitial_ambient_empty (K : Type) [Field K] [NumberField K] (m : ℕ) (η : ℝ) :
    abnormalInitialEstimate K m 0 (m+1) η := by
  intro A _; refine ⟨1,zero_lt_one,?_⟩
  intro F B geo normal _ hB
  have empty : abnormalInitialPoints F (m+1) B (A*B^((0:ℝ)/m)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨_,V,rank,_,_,miss⟩
    have top := Submodule.eq_top_of_finrank_eq (rank.trans (finrank_fin_fun K).symm)
    exact miss (top.symm ▸ normalInitial_ambient geo normal)
  simp only [Nat.cast_zero,empty,CardBound,Set.ncard_empty,Nat.cast_zero]
  exact ⟨Set.finite_empty,by positivity⟩

private theorem initialParents_pointBound (K : Type) [Field K] [NumberField K] (m k l : ℕ)
    (hm : 0 < m) (hk : k ≤ m) (hl : 3 ≤ l) (dims : k+l = m+1) {A η : ℝ} (hA : 1 ≤ A) (hη : 0 < η)
    (abnormal : abnormalInitialEstimate K m k l η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)) (B : ℝ), geoForm 3 F → ¬singularCodim F 1 →
      6 ≤ effective F → 2 ≤ B →
      CardBound {p ∈ atHeight (hypersurface F) B | ∃ V : Submodule K (Vec K (m+1)),
        finrank K V = l ∧ planeHeight V ≤ A*B^((k:ℝ)/m) ∧ p.rep ∈ V ∧ ¬markedIntegralSection F V p.rep l}
        (C*B^((m:ℝ)-1+η)) := by
  obtain ⟨c,hc,bad⟩ := abnormal A hA
  obtain ⟨d,hd,singular⟩ := initialSingularPoints_at_cutoff K m k l hm hk hl dims hA hη
  refine ⟨c+d,by positivity,?_⟩
  intro F B geo normal rank hB
  rw [add_mul]
  apply ((bad F B geo normal rank hB).union (singular F B (by linarith))).subset
  rintro p ⟨hp,V,rk,cap,xV,miss⟩
  by_cases good : normalInitialSection F V l
  · exact Or.inr ⟨hp,V,rk,cap,good,xV,miss⟩
  · exact Or.inl ⟨hp,V,rk,cap,xV,good⟩

/-- Only points on abnormal initial sections remain. The constants for
the two parent ranks may differ; their minimum frame is shared. -/
theorem regularMinimumExceptions_of_abnormal (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (s : ℕ) {η : ℝ} (hη : 0 < η)
    (first : abnormalInitialEstimate K (s+6) (s+1) 6 η)
    (second : abnormalInitialEstimate K (s+6) s 7 η) : regularMinimumExceptionCount K s η := by
  obtain ⟨a,ha,firstHeight⟩ := minimumPrefix_height lattice K (s+6) (s+1) (by omega) (by omega)
  obtain ⟨b,hb,secondHeight⟩ := minimumPrefix_height lattice K (s+6) s (by omega) (by omega)
  obtain ⟨c,hc,firstPoints⟩ := initialParents_pointBound K (s+6) (s+1) 6
    (by omega) (by omega) (by decide) (by omega) ha hη first
  obtain ⟨d,hd,secondPoints⟩ := initialParents_pointBound K (s+6) s 7
    (by omega) (by omega) (by decide) (by omega) hb hη second
  obtain ⟨_,_,frame⟩ := pointAnnihilator_orderedFrame lattice K (s+6)
  refine ⟨c+d,by positivity,?_⟩
  intro F B geo normal rank hB
  rw [show ((s+6:ℕ):ℝ)+1-2+η = ((s+6:ℕ):ℝ)-1+η by ring,add_mul]
  apply ((firstPoints F B geo normal rank hB).union (secondPoints F B geo normal rank hB)).subset
  rintro p ⟨hp,miss⟩
  obtain ⟨z,ind,span,_,bounds,_⟩ := frame p
  have box (i) := (bounds i).2
  let V (k) := coordinateAnnihilator (normalPrefix z k)
  have dim {k} (hk : k ≤ s+6) : finrank K (V k) = (s+6)+1-k := by
    have eq := coordinateAnnihilator_rank (normalPrefix z k)
    rw [normalPrefix_rank z ind hk] at eq
    change k + finrank K (V k) = (s+6)+1 at eq; omega
  have through {k} (hk : k ≤ s+6) : p.rep ∈ V k := by
    have le : normalPrefix z k ≤ coordinateAnnihilator (K ∙ p.rep) :=
      (normalPrefix_mono z hk).trans_eq ((normalPrefix_full z).trans span)
    exact (mem_coordinateAnnihilator _ _).mpr fun y hy ↦ (dotProduct_comm ..).trans
      ((mem_coordinateAnnihilator _ _).mp (le hy) p.rep (Submodule.mem_span_singleton_self _))
  by_cases marked : markedIntegralSection F (V (s+1)) p.rep 6
  · right
    exact ⟨hp,V s,(dim (by omega)).trans (by omega),secondHeight p z ind box B (by linarith) hp.2,
      through (by omega),fun other ↦ miss ⟨z,ind,span,box,marked,other⟩⟩
  · left
    exact ⟨hp,V (s+1),(dim (by omega)).trans (by omega),firstHeight p z ind box B (by linarith) hp.2,
      through (by omega),marked⟩

end DimensionGrowth
