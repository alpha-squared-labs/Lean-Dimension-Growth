/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarIsolatedSums
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSmoothFiveRows
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The complete Fourier table for a five-variable slice with isolated
singularities. The zero row subtracts the original joint density, and
the two marginal cubic indicators remain in every row. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

def fourPolarIsolatedFiveTable : List (ℝ × ℕ) := [(3/2,0),(2,2),(5/2,5)]

theorem fourPolar_isolatedFive_endpointRows (sections : Claim.allGeometricSections)
    (marmon : Claim.affineCompleteIntersection) (weil : Claim.smoothLeadingFormSum) :
    ∃ b p₀ : ℕ, ∃ C ≥ (1:ℝ), ∀ (k : Type) [Field k] [Fintype k],
      p₀<ringChar k → Fintype.card k=ringChar k →
      ∀ (q f : Poly k 5) (Q F : Poly k 6) (ψ : AddChar k ℂ), ψ≠1 →
      q.totalDegree=2 → f.totalDegree=3 → smoothTop f →
      affineDim {x | eval x (atInfinity q)=0 ∧ eval x (atInfinity f)=0}=3 →
      dimAtMost (singularCI ![atInfinity q,atInfinity f]) 1 →
      Q.IsHomogeneous 2 → F.IsHomogeneous 3 → dimAtMost (singularCI ![geometric Q,geometric F]) 1 →
      fourPolarCommonCritical (geometric Q) (geometric F)⊆{0} →
      (∀ x : Vec k 5, (eval (Fin.snoc x 1) Q=0 ∧ eval (Fin.snoc x 1) F=0) ↔
        (eval x q=0 ∧ eval x f=0)) →
      rows (singleFT ψ (fun x ↦ centered (f+q) Set.univ x * centered f Set.univ x))
        fourPolarIsolatedFiveTable b C := by
  obtain ⟨b,p,c,_,projective⟩ := fourPolar_isolatedProjective_nonzero sections 5 (Or.inr rfl)
  obtain ⟨d,zero⟩ := polarSlice_zeroFrequency marmon 5 (by decide)
  let C := max 1 (max c d+64)
  refine ⟨max b 11,max p 3,C,le_max_left ..,?_⟩
  intro k _ _ char prime q f Q F ψ nontriv qdeg fdeg top dim inf quad cubic isolated critical agrees
  let R := residueSize k
  have rp : 0<R := Nat.cast_pos.mpr Fintype.card_pos
  have ro : 1≤R := Nat.one_le_cast.mpr Fintype.card_pos
  have cop : Nat.Coprime 3 (ringChar k) :=
    ((CharP.char_is_prime k (ringChar k)).coprime_iff_not_dvd.mpr fun divides ↦
      ((le_max_right p 3).trans_lt char).not_ge (Nat.le_of_dvd (by decide) divides)).symm
  obtain ⟨J,jc,cod,profile⟩ := projective k ((le_max_left ..).trans_lt char) Q F quad cubic isolated critical
  let S (a : ℝ × ℕ) : Set (Vec (Alg k) 5) := if a.2=0 then Set.univ else if a.2=2 then J else {0}
  let O : Chart (Alg k) 5 := ⟨[],[]⟩
  let Z : Chart (Alg k) 5 := ⟨List.ofFn X,[]⟩
  have all : complexity (Set.univ : Set (Vec (Alg k) 5)) (max b 11) := by
    have h : O.bounded 5 := by simp [O,Chart.bounded]
    simpa [O,Chart.carrier] using (Chart.complexity_carrier h).enlarge (le_max_right b 11)
  have pt : complexity ({0} : Set (Vec (Alg k) 5)) (max b 11) := by
    have h : Z.bounded 5 := by simp [Z,Chart.bounded]
    have eq : Z.carrier={0} := by ext x;simp [Z,Chart.carrier,funext_iff,Fin.forall_fin_succ]
    exact eq ▸ (Chart.complexity_carrier h).enlarge (le_max_right b 11)
  refine ⟨S,?_,?_⟩
  · intro a ha
    simp only [fourPolarIsolatedFiveTable,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨by simpa [S] using all,Or.inr ⟨by decide,by simp [S,affineDim_univ]⟩⟩
    · exact ⟨by simpa [S] using jc.enlarge (le_max_left b 11),by simpa [S] using cod⟩
    · exact ⟨by simpa [S] using pt,Or.inr ⟨le_rfl,by simpa [S] using
        (affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton (0 : Vec (Alg k) 5))))⟩⟩
  intro v
  have joined := fiveSmooth_marginals weil q f ψ nontriv qdeg fdeg top cop v
  rw [polarCenteredIndicator_FT (by decide : 2≤5) ψ nontriv q f v] at joined
  have pay {c₀ β : ℝ} (le : c₀≤max c d) (size : 3/2≤β)
      (amp : ‖phaseSum ψ {x | eval x q=0 ∧ eval x f=0} (dot v) -
        (if v=0 then (Fintype.card k:ℂ)^(5-2) else 0)‖≤c₀*R^β) :
      ‖singleFT ψ (fun x ↦ centered (f+q) Set.univ x*centered f Set.univ x) v‖ ≤ C*R^β := by
    have marg : 64*R^(3/2:ℝ)≤64*R^β := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ro size) (by norm_num)
    calc
      _ ≤ c₀*R^β+64*R^β := joined.trans (add_le_add amp marg)
      _ = (c₀+64)*R^β := (add_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ((add_le_add le (le_refl 64)).trans (le_max_right ..))
        (Real.rpow_nonneg rp.le _)
  by_cases nv : v=0
  · subst v
    refine ⟨(5/2,5),by simp [fourPolarIsolatedFiveTable],?_,?_⟩
    · change extendVec (algebraMap k (Alg k)) 0∈({0}:Set (Vec (Alg k) 5))
      exact funext fun _ ↦ map_zero _
    apply pay (le_max_right ..) (by norm_num)
    have amp := zero k prime q f ψ 0 qdeg fdeg (by norm_num;exact dim) (by decide) (by simpa using inf)
    simpa [R] using amp
  have eq : {x : Vec k 5 | eval (Fin.snoc x 1) Q=0 ∧ eval (Fin.snoc x 1) F=0} =
      {x | eval x q=0 ∧ eval x f=0} := Set.ext agrees
  have amp := profile v ψ nontriv nv
  rw [eq] at amp
  let w := extendVec (algebraMap k (Alg k)) v
  by_cases bad : w∈J
  · refine ⟨(2,2),by simp [fourPolarIsolatedFiveTable],by simpa [S] using bad,pay (le_max_left ..) (by norm_num) ?_⟩
    rw [ite_eq_right nv,sub_zero]
    change ‖_‖≤c*R^(((5:ℝ)-2+((if w∈J then 1 else 0 : ℕ):ℝ))/2) at amp
    rw [ite_eq_left bad] at amp
    convert amp using 2; norm_num
  · refine ⟨(3/2,0),by simp [fourPolarIsolatedFiveTable],by simp [S],pay (le_max_left ..) le_rfl ?_⟩
    rw [ite_eq_right nv,sub_zero]
    change ‖_‖≤c*R^(((5:ℝ)-2+((if w∈J then 1 else 0 : ℕ):ℝ))/2) at amp
    rw [ite_eq_right bad] at amp
    convert amp using 2; norm_num

end DimensionGrowth
