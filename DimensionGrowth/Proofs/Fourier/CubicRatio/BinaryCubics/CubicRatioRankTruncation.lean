/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphAmplitude
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankRealization
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePhaseCoordinateGraph
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Uniform graph complexity, descent and degree truncation for the
original cubic ratio family. The linear frequency on the ratio is
minus kappa, as in the defining arithmetic sum. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth
namespace CubicRatio
variable {k : Type} [Field k] {m : ℕ}
private theorem fractionGraph {K : Type} [Field K] {n : ℕ} (D Q P : Poly K n) (f : Vec K n → K)
    (dD : D.totalDegree ≤ 2) (dQ : Q.totalDegree ≤ 2) (dP : P.totalDegree ≤ 4)
    (nz : ∀ x, eval x D ≠ 0 → eval x Q ≠ 0)
    (rep : ∀ x, eval x D ≠ 0 → f x * eval x Q = eval x P) :
    complexity (functionGraph {x | eval x D ≠ 0} f) ((n+1)+4+1) := by
  let lift := rename (Fin.castAdd 1 : Fin n → Fin (n+1)) (R := K)
  let E := X (Fin.last n) * lift Q - lift P
  let G : Chart K (n+1) := ⟨[E],[lift D]⟩
  have l (A : Poly K n) : (lift A).totalDegree ≤ A.totalDegree := totalDegree_rename_le ..
  have de : E.totalDegree ≤ 4 := (totalDegree_sub ..).trans (max_le
    ((totalDegree_mul ..).trans ((Nat.add_le_add (TauCeti.totalDegree_X_le _) ((l Q).trans dQ)).trans (by decide)))
    ((l P).trans dP))
  have cap : G.bounded 4 := by
    refine ⟨by change 2 ≤ 4; decide,?_⟩
    intro B mem
    change B ∈ [E]++[lift D] at mem
    simp at mem
    rcases mem with rfl|rfl
    · exact de
    · exact ((l D).trans dD).trans (by decide)
  convert Chart.complexity_carrier cap using 1
  ext y
  let x := front (n := 1) y
  change (eval x D ≠ 0 ∧ y (Fin.last n) = f x) ↔ y ∈ G.carrier
  have test (T : Poly K n) : eval y (lift T) = eval x T := eval_rename ..
  simp only [G,E,Chart.carrier,Set.mem_ofPred_eq,List.mem_singleton,forall_eq,eval_sub,eval_mul,eval_X,test,sub_eq_zero]
  constructor
  · rintro ⟨hd,h⟩; exact ⟨h ▸ rep x hd,hd⟩
  · rintro ⟨eq,hd⟩; exact ⟨hd,mul_right_cancel₀ (nz x hd) (eq.trans (rep x hd).symm)⟩

/-- An explicit uniform bound for the domain and both graphs. -/
theorem phase_bounded (P : Poly k m) (deg : P.totalDegree ≤ 3) (U : k) :
    (ratioPhase P U).bounded (((m+1)+(m+1)+1)+4+1) := by
  let n := m+1
  let K := Alg k
  let ι := algebraMap k K
  let c (i : Fin n) : Poly K (n+n) := X (i.natAdd n)
  let l (i : Fin n) : Poly K (n+n) := X (i.castAdd n)
  let r := c (Fin.last m)
  let D := r*(1-r)
  let J := rename (fun i : Fin m ↦ (i.castAdd 1).natAdd n) (R := K)
  let V := (∑ i : Fin m, l i.castSucc*c i.castSucc) - l (Fin.last m)*r
  let N := C (ι U)* J (geometric P) + V*D
  let Z := ratioPhase P U
  let W : Set (Vec K (n+n)) := {x | eval x D ≠ 0}
  have dc (i : Fin n) : (c i).totalDegree ≤ 1 := TauCeti.totalDegree_X_le _
  have dl (i : Fin n) : (l i).totalDegree ≤ 1 := TauCeti.totalDegree_X_le _
  have dr : r.totalDegree ≤ 1 := dc _
  have dD : D.totalDegree ≤ 2 := (totalDegree_mul ..).trans (Nat.add_le_add dr
    ((totalDegree_sub ..).trans (max_le (by simp) dr)))
  have dV : V.totalDegree ≤ 2 := (totalDegree_sub ..).trans (max_le
    (totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans (Nat.add_le_add (dl _) (dc _)))
    ((totalDegree_mul ..).trans (Nat.add_le_add (dl _) dr)))
  have dN : N.totalDegree ≤ 4 := (totalDegree_add ..).trans (max_le
    ((totalDegree_mul ..).trans (by
      simp only [totalDegree_C,zero_add]
      apply (totalDegree_rename_le ..).trans
      simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using deg.trans (by decide : 3≤4)))
    ((totalDegree_mul ..).trans (Nat.add_le_add dV dD)))
  have mask : joint Z.domain=W := by
    ext x
    change (x ((Fin.last m).natAdd n) ≠ 0 ∧ x ((Fin.last m).natAdd n) ≠ 1) ↔ eval x D ≠ 0
    simp only [D,r,c,map_mul,map_sub,map_one,eval_X,mul_ne_zero_iff,sub_ne_zero]
    exact and_congr_right fun _ ↦ ne_comm
  have rep (x : Vec K (n+n)) (hd : eval x D ≠ 0) :
      Z.value (front x) (back x) * eval x D = eval x N := by
    have pull : eval x (J (geometric P)) = eval (front (back (m:=n) x)) (geometric P) := eval_rename ..
    let q := eval x D
    have de : (back (m:=n) x (Fin.last m))*(1-back (m:=n) x (Fin.last m)) = q := by simp [q,D,r,c,back]
    have ve : dot (front (front (n:=n) x)) (front (back (m:=n) x)) - front (n:=n) x (Fin.last m)*back (m:=n) x (Fin.last m) = eval x V := by
      simp only [V,eval_sub,eval_sum,eval_mul,r,c,l,eval_X,dot,front,back]; rfl
    simp only [Z,ratioPhase,N,map_add,map_mul,eval_C,pull,de]
    change (_/q+_ - _) * q = _ + eval x V*q
    rw [add_sub_assoc,ve,add_mul,div_mul_cancel₀ _ hd]

  let C₀ : Chart K (n+n) := ⟨[],[D]⟩
  have cap : C₀.bounded 2 := by
    refine ⟨by change 1 ≤ 2; decide,?_⟩
    intro B mem
    change B ∈ []++[D] at mem
    obtain rfl : B=D := by simpa using mem
    exact dD
  have cw : W=C₀.carrier := by ext x; simp [W,C₀,Chart.carrier]
  change complexity (joint Z.domain) _ ∧ complexity (functionGraph (joint Z.domain) _) _ ∧
    complexity (functionGraph (joint Z.domain) _) _ ∧ regOn (joint Z.domain) _ ∧ regOn (joint Z.domain) _ ∧ _
  rw [mask]
  refine ⟨((cw ▸ Chart.complexity_carrier cap) : complexity W ((n+n)+2+1)).enlarge (by omega),
    fractionGraph D D N _ dD dD dN (fun _ ↦ id) rep,
    fractionGraph D 1 1 _ dD (by simp) (by simp) (by simp)
      (by intro x _; simp [ratioPhase]),?_,?_,?_⟩
  · exact fun x hx ↦ ⟨N,D,hx,fun y hy _ ↦ rep y hy⟩
  · exact fun x _ ↦ ⟨1,1,by simp,fun _ _ _ ↦ by simp [ratioPhase]⟩
  · simp [ratioPhase]

/-- Actual shared ranks vanish in all degrees exceeding twice the original
number of source coordinates. -/
theorem rank_above [Fintype k] (odd : ringChar k ≠ 2) (P : Poly k m) (deg : P.totalDegree ≤ 3)
    (U : k) (ψ : AddChar k ℂ) (z : Vec (Alg k) (m+1)) (i : ℕ) (hi : 2*(m+1) < i) :
    referenceEtale.rank (ratioPhase P U) ψ z i = 0 := by
  apply geometricGraphRanks_above_dimension referenceEtaleGraphSeed geometricCoefficientEmbedding _ (phase_bounded P deg U)
    z odd ψ (d:=m+1) _ hi
  exact (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _)

/-- The full high-degree support in three variables uses exactly four
possible degrees, including at nonrational geometric frequencies. -/
theorem ternaryHighSupport [Fintype k] (odd : ringChar k ≠ 2) (P : Poly k 3) (deg : P.totalDegree ≤ 3)
    (U : k) (ψ : AddChar k ℂ) :
    {z | ∃ i ≥ 5, referenceEtale.rank (ratioPhase P U) ψ z i ≠ 0} =
      ⋃ j : Fin 4, {z | referenceEtale.rank (ratioPhase P U) ψ z (5+j.val) ≠ 0} := by
  ext z
  simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
  constructor
  · rintro ⟨i,lo,live⟩
    have hi : i ≤ 8 := le_of_not_gt fun h ↦ live (rank_above odd P deg U ψ z i h)
    exact ⟨⟨i-5,by omega⟩,(by omega : 5+(i-5)=i) ▸ live⟩
  · rintro ⟨i,live⟩
    exact ⟨_,by omega,live⟩

end CubicRatio
end DimensionGrowth
