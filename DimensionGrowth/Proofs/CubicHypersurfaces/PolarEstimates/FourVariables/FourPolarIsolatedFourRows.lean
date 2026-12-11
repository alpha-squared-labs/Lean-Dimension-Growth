/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarIsolatedSums
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSurfaceZeroFrequency
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSliceFrequencies
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The isolated four-variable projective (2,3) slice, with both cubic endpoints centered.
The full geometric pencil supplies the nonzero rows and the homogeneous cone count supplies zero. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

def fourPolarIsolatedFourTable : List (ℝ × ℕ) := [(1,0),(3/2,2),(3/2,4)]

private theorem fourVariable_marginals (weil : Claim.smoothLeadingFormSum)
    {k : Type} [Field k] [Fintype k] (q f : Poly k 4) (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (qdeg : q.totalDegree=2) (fdeg : f.totalDegree=3) (top : smoothTop f)
    (prime : Nat.Coprime 3 (ringChar k)) (v : Vec k 4) :
    ‖singleFT ψ (fun x ↦ centered (f+q) Set.univ x * centered f Set.univ x) v‖ ≤
      ‖singleFT ψ (polarCenteredIndicator q f) v‖+32*residueSize k^(1:ℝ) := by
  have less : q.totalDegree<f.totalDegree := by omega
  have plusdeg := (totalDegree_add_eq_left_of_totalDegree_lt less).trans fdeg
  have same : atInfinity (f+q)=atInfinity f := by
    simp only [atInfinity,plusdeg,fdeg,map_add,homogeneousComponent_eq_zero 3 _ (by omega : q.totalDegree<3),add_zero]
  have left := smoothCubic_centeredFT weil ψ nontriv (f+q) plusdeg prime (same ▸ top) v
  have right := smoothCubic_centeredFT weil ψ nontriv f fdeg prime top v
  let R := residueSize k
  have rp : 0<R := Nat.cast_pos.mpr Fintype.card_pos
  rw [polarCenteredEndpoints_FT]
  apply (norm_sub_le ..).trans
  apply add_le_add le_rfl
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  change R⁻¹*_≤32*R^(1:ℝ)
  calc
    _ ≤ R⁻¹*((2:ℝ)^4*R^((4:ℝ)/2)+(2:ℝ)^4*R^((4:ℝ)/2)) :=
      mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add left right)) (inv_nonneg.mpr rp.le)
    _ = _ := by norm_num [Real.rpow_one,Real.rpow_two]; field_simp [rp.ne'];ring

theorem fourPolar_isolatedFour_endpointRows (sections : Claim.allGeometricSections)
    (marmon : Claim.affineCompleteIntersection) (weil : Claim.smoothLeadingFormSum) :
    ∃ b p₀ : ℕ, ∃ C ≥ (1:ℝ), ∀ (k : Type) [Field k] [Fintype k],
      p₀<ringChar k → Fintype.card k=ringChar k →
      ∀ (q f : Poly k 4) (Q F : Poly k 5) (ψ : AddChar k ℂ), ψ≠1 →
      q.totalDegree=2 → f.totalDegree=3 → smoothTop f →
      Q.IsHomogeneous 2 → F.IsHomogeneous 3 → dimAtMost (singularCI ![geometric Q,geometric F]) 1 →
      fourPolarCommonCritical (geometric Q) (geometric F)⊆{0} →
      (∀ x : Vec k 4, (eval (Fin.snoc x 1) Q=0 ∧ eval (Fin.snoc x 1) F=0) ↔
        (eval x q=0 ∧ eval x f=0)) →
      rows (singleFT ψ (fun x ↦ centered (f+q) Set.univ x * centered f Set.univ x))
        fourPolarIsolatedFourTable b C := by
  obtain ⟨b,p,c,_,projective⟩ := fourPolar_isolatedProjective_nonzero sections 4 (Or.inl rfl)
  obtain ⟨d,_,zero⟩ := fourPolar_isolatedSurface_zeroFrequency marmon
  let C := max 1 (max c d+32)
  refine ⟨max b 9,max p 3,C,le_max_left ..,?_⟩
  intro k _ _ char prime q f Q F ψ nontriv qdeg fdeg top quad cubic isolated critical agrees
  let R := residueSize k
  have rp : 0<R := Nat.cast_pos.mpr Fintype.card_pos
  have ro : 1≤R := Nat.one_le_cast.mpr Fintype.card_pos
  have cop : Nat.Coprime 3 (ringChar k) :=
    ((CharP.char_is_prime k (ringChar k)).coprime_iff_not_dvd.mpr fun divides ↦
      ((le_max_right p 3).trans_lt char).not_ge (Nat.le_of_dvd (by decide) divides)).symm
  obtain ⟨J,jc,cod,profile⟩ := projective k ((le_max_left ..).trans_lt char) Q F quad cubic isolated critical
  let S (a : ℝ × ℕ) : Set (Vec (Alg k) 4) := if a.2=0 then Set.univ else if a.2=2 then J else {0}
  let O : Chart (Alg k) 4 := ⟨[],[]⟩
  let Z : Chart (Alg k) 4 := ⟨List.ofFn X,[]⟩
  have all : complexity (Set.univ : Set (Vec (Alg k) 4)) (max b 9) := by
    have h : O.bounded 4 := by simp [O,Chart.bounded]
    simpa [O,Chart.carrier] using (Chart.complexity_carrier h).enlarge (le_max_right b 9)
  have pt : complexity ({0} : Set (Vec (Alg k) 4)) (max b 9) := by
    have h : Z.bounded 4 := by simp [Z,Chart.bounded]
    have eq : Z.carrier={0} := by ext x;simp [Z,Chart.carrier,funext_iff,Fin.forall_fin_succ]
    exact eq ▸ (Chart.complexity_carrier h).enlarge (le_max_right b 9)
  refine ⟨S,?_,?_⟩
  · intro a ha
    simp only [fourPolarIsolatedFourTable,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨by simpa [S] using all,Or.inr ⟨by decide,by simp [S,affineDim_univ]⟩⟩
    · exact ⟨by simpa [S] using jc.enlarge (le_max_left b 9),by simpa [S] using cod⟩
    · exact ⟨by simpa [S] using pt,Or.inr ⟨le_rfl,by simpa [S] using
        (affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton (0 : Vec (Alg k) 4))))⟩⟩
  intro v
  have joined := fourVariable_marginals weil q f ψ nontriv qdeg fdeg top cop v
  rw [polarCenteredIndicator_FT (by decide : 2≤4) ψ nontriv q f v] at joined
  have pay {c₀ β : ℝ} (le : c₀≤max c d) (size : 1≤β)
      (amp : ‖phaseSum ψ {x | eval x q=0 ∧ eval x f=0} (dot v) -
        (if v=0 then (Fintype.card k:ℂ)^(4-2) else 0)‖≤c₀*R^β) :
      ‖singleFT ψ (fun x ↦ centered (f+q) Set.univ x*centered f Set.univ x) v‖ ≤ C*R^β := by
    have marg : 32*R^(1:ℝ)≤32*R^β := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ro size) (by norm_num)
    calc
      _ ≤ c₀*R^β+32*R^β := joined.trans (add_le_add amp marg)
      _ = (c₀+32)*R^β := (add_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ((add_le_add le (le_refl 32)).trans (le_max_right ..))
        (Real.rpow_nonneg rp.le _)
  have eq : {x : Vec k 4 | eval (Fin.snoc x 1) Q=0 ∧ eval (Fin.snoc x 1) F=0} =
      {x | eval x q=0 ∧ eval x f=0} := Set.ext agrees
  by_cases nv : v=0
  · subst v
    refine ⟨(3/2,4),by simp [fourPolarIsolatedFourTable],?_,?_⟩
    · change extendVec (algebraMap k (Alg k)) 0∈({0}:Set (Vec (Alg k) 4))
      exact funext fun _ ↦ map_zero _
    apply pay (le_max_right ..) (by norm_num)
    have amp := zero k prime Q F quad cubic isolated
    rw [eq] at amp
    rw [ite_eq_left rfl,phaseSum_zeroFrequency]
    let S := {x : Vec k 4 | eval x q=0 ∧ eval x f=0}
    have cast (a b e : ℕ) : ‖(a:ℂ)-(b:ℂ)^e‖=|(a:ℝ)-(b:ℝ)^e| := by
      simpa only [Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_natCast] using
        (Complex.norm_real ((a:ℝ)-(b:ℝ)^e)).trans (Real.norm_eq_abs _)
    exact (cast S.ncard (Fintype.card k) 2).trans_le amp
  have amp := profile v ψ nontriv nv
  rw [eq] at amp
  let w := extendVec (algebraMap k (Alg k)) v
  by_cases bad : w∈J
  · refine ⟨(3/2,2),by simp [fourPolarIsolatedFourTable],by simpa [S] using bad,pay (le_max_left ..) (by norm_num) ?_⟩
    rw [ite_eq_right nv,sub_zero]
    change ‖_‖≤c*R^(((4:ℝ)-2+((if w∈J then 1 else 0 : ℕ):ℝ))/2) at amp
    rw [ite_eq_left bad] at amp
    convert amp using 2; norm_num
  · refine ⟨(1,0),by simp [fourPolarIsolatedFourTable],by simp [S],pay (le_max_left ..) le_rfl ?_⟩
    rw [ite_eq_right nv,sub_zero]
    change ‖_‖≤c*R^(((4:ℝ)-2+((if w∈J then 1 else 0 : ℕ):ℝ))/2) at amp
    rw [ite_eq_right bad] at amp
    convert amp using 2; norm_num

end DimensionGrowth
