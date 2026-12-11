/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSmoothSectionSums
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSliceCentering
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSliceFrequencies

/-! Frequency rows of a smooth five-variable midpoint slice. The exceptional
frequency is precisely zero. Its codimension is five even after a linear
twist, while all nonzero joint sums admit square-root cancellation. -/

@[expose] public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

def fourPolarSmoothFiveTable : List (ℝ × ℕ) := [(3/2,0),(2,5)]

/-- Both marginal cubic terms subtracted when centering are retained. In
width five, their combined cost after division by the field size is
at most (64 Q^{3/2}), uniformly for every frequency. -/
private theorem fiveSmooth_marginals (weil : Claim.smoothLeadingFormSum)
    {k : Type} [Field k] [Fintype k] (q f : Poly k 5) (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (qdeg : q.totalDegree=2) (fdeg : f.totalDegree=3) (top : smoothTop f)
    (prime : Nat.Coprime 3 (ringChar k)) (v : Vec k 5) :
    ‖singleFT ψ (fun x ↦ centered (f+q) Set.univ x * centered f Set.univ x) v‖ ≤
      ‖singleFT ψ (polarCenteredIndicator q f) v‖+64*residueSize k^(3/2:ℝ) := by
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
  change R⁻¹*_≤64*R^(3/2:ℝ)
  calc
    _ ≤ R⁻¹*((2:ℝ)^5*R^((5:ℝ)/2)+(2:ℝ)^5*R^((5:ℝ)/2)) :=
      mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add left right)) (inv_nonneg.mpr rp.le)
    _ = _ := by rw [show (3/2:ℝ)=5/2-1 by norm_num,Real.rpow_sub rp,Real.rpow_one];ring

/-- A smooth projective closure and smooth infinity on a five-variable
slice give the finite-field frequency profile used on every good offset
in the first row of the polar pencil estimates in singular codimension four. -/
theorem fourPolar_smoothFive_endpointRows (sections : Claim.allGeometricSections)
    (marmon : Claim.affineCompleteIntersection) (weil : Claim.smoothLeadingFormSum) :
    ∃ C ≥ (1:ℝ), ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k],
      p₀<ringChar k → Fintype.card k=ringChar k →
      ∀ (q f : Poly k 5) (Q F : Poly k 6) (ψ : AddChar k ℂ), ψ≠1 →
        q.totalDegree=2 → f.totalDegree=3 → smoothTop f →
        affineDim {x | eval x (atInfinity q)=0 ∧ eval x (atInfinity f)=0}=3 →
        dimAtMost (singularCI ![atInfinity q,atInfinity f]) 0 →
        Q.IsHomogeneous 2 → F.IsHomogeneous 3 → dimAtMost (singularCI ![geometric Q,geometric F]) 0 →
        (∀ x : Vec k 5, (eval (Fin.snoc x 1) Q=0 ∧ eval (Fin.snoc x 1) F=0) ↔
          (eval x q=0 ∧ eval x f=0)) →
        rows (singleFT ψ (fun x ↦ centered (f+q) Set.univ x * centered f Set.univ x))
          fourPolarSmoothFiveTable 11 C := by
  obtain ⟨p,c,_,projective⟩ := fourPolar_smoothProjective_nonzero sections 5 (Or.inr rfl)
  obtain ⟨d,zero⟩ := polarSlice_zeroFrequency marmon 5 (by decide)
  let C := max 1 (max c d+64)
  refine ⟨C,le_max_left ..,max p 3,?_⟩
  intro k _ _ char prime q f Q F ψ nontriv qdeg fdeg top dim inf regQ regF smooth agrees
  let R := residueSize k
  have rp : 0<R := Nat.cast_pos.mpr Fintype.card_pos
  have ro : 1≤R := Nat.one_le_cast.mpr Fintype.card_pos
  have cop : Nat.Coprime 3 (ringChar k) :=
    ((CharP.char_is_prime k (ringChar k)).coprime_iff_not_dvd.mpr fun divides ↦
      ((le_max_right p 3).trans_lt char).not_ge (Nat.le_of_dvd (by decide) divides)).symm
  let S (a : ℝ × ℕ) : Set (Vec (Alg k) 5) := if a.2=0 then Set.univ else {0}
  have all : complexity (Set.univ : Set (Vec (Alg k) 5)) 11 := by
    let U : Chart (Alg k) 5 := ⟨[],[]⟩
    have h : U.bounded 5 := by simp [U,Chart.bounded]
    simpa [U,Chart.carrier] using (Chart.complexity_carrier h)
  have pt : complexity ({0} : Set (Vec (Alg k) 5)) 11 := by
    let Z : Chart (Alg k) 5 := ⟨List.ofFn X,[]⟩
    have h : Z.bounded 5 := by simp [Z,Chart.bounded]
    have eq : Z.carrier={0} := by ext x;simp [Z,Chart.carrier,funext_iff,Fin.forall_fin_succ]
    exact eq ▸ Chart.complexity_carrier h
  have join (v : Vec k 5) := fiveSmooth_marginals weil q f ψ nontriv qdeg fdeg top cop v
  refine ⟨S,?_,?_⟩
  · intro a ha
    simp only [fourPolarSmoothFiveTable,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact ⟨by simpa [S] using all,Or.inr ⟨by decide,by simp [S,affineDim_univ]⟩⟩
    · exact ⟨by simpa [S] using pt,Or.inr ⟨le_rfl,by simpa [S] using
        (affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton (0 : Vec (Alg k) 5))))⟩⟩
  intro v
  have joinv := join v
  rw [polarCenteredIndicator_FT (by decide : 2≤5) ψ nontriv q f v] at joinv
  by_cases nv : v=0
  · subst v
    rw [ite_eq_left rfl] at joinv
    refine ⟨(2,5),by simp [fourPolarSmoothFiveTable],?_,?_⟩
    · change extendVec (algebraMap k (Alg k)) 0∈({0}:Set (Vec (Alg k) 5))
      exact funext fun _ ↦ map_zero _
    have zj := zero k prime q f ψ (-1) qdeg fdeg (by norm_num;exact dim) (by decide) (by norm_num;exact inf)
    have zbound : ‖phaseSum ψ {x | eval x q=0 ∧ eval x f=0} (dot (0:Vec k 5))-
        (Fintype.card k:ℂ)^(5-2)‖≤d*R^(2:ℝ) := by convert zj using 2; norm_num [R]
    have error : 64*R^(3/2:ℝ)≤64*R^(2:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ro (by norm_num)) (by norm_num)
    calc
      _ ≤ d*R^(2:ℝ)+64*R^(2:ℝ) := joinv.trans (add_le_add zbound error)
      _ = (d+64)*R^(2:ℝ) := (add_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ((add_le_add (le_max_right c d) (le_refl 64)).trans (le_max_right ..))
        (Real.rpow_nonneg rp.le _)
  · refine ⟨(3/2,0),by simp [fourPolarSmoothFiveTable],by simp [S],?_⟩
    rw [ite_eq_right nv,sub_zero] at joinv
    have eq : {x : Vec k 5 | eval (Fin.snoc x 1) Q=0 ∧ eval (Fin.snoc x 1) F=0} =
        {x | eval x q=0 ∧ eval x f=0} := Set.ext agrees
    have estimate := projective k ((le_max_left ..).trans_lt char) Q F v ψ nontriv nv regQ regF smooth
    rw [eq] at estimate
    have amp : ‖phaseSum ψ {x | eval x q=0 ∧ eval x f=0} (dot v)‖≤c*R^(3/2:ℝ) := by
      convert estimate using 2; norm_num [R]
    calc
      _ ≤ c*R^(3/2:ℝ)+64*R^(3/2:ℝ) := joinv.trans (add_le_add amp le_rfl)
      _ = (c+64)*R^(3/2:ℝ) := (add_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ((add_le_add (le_max_left c d) (le_refl 64)).trans (le_max_right ..))
        (Real.rpow_nonneg rp.le _)

end DimensionGrowth
