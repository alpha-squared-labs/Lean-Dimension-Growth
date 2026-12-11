/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistExceptionalLocus
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTraceBounds
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums

/-! Two reductions of `Claim.topDegreeTwists`. The Fourier reduction uses the ordinary support
bound and constructibility from `Claim.fourierSupport`. The constant-phase reduction uses
geometric cohomological dimension and the comparison on a smooth dense open. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth

private theorem topTwist_finiteUnion {k : Type} [Field k] {m e t : ℕ}
    (S : Fin t → Set (Vec k m)) (bounds : ∀ i,codimAtLeast (S i) e) : codimAtLeast (⋃ i,S i) e := by
  induction t with
  | zero => exact Or.inl (by simp)
  | succ t ih =>
    rw [show (⋃ i,S i)=S 0∪⋃ i : Fin t,S i.succ by ext; simp [Fin.exists_fin_succ]]
    exact codimAtLeast_union (bounds 0) (ih (fun i ↦ S i.succ) (fun i ↦ bounds i.succ))

/-- Conversion of a strict cutoff below 2e into the square-root saving
in the original residue field, uniformly in all parameters. -/
theorem topTwist_cutoffTrace (H : EtaleData) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (b : ℕ) :
    ∃ C p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k → ringChar k≠2 →
      ∀ (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ), T.size b → ψ≠1 →
      ∀ (z : Vec k p) (w : Vec k m) (e : ℕ), 0<e →
      let ι := Algebra.ofId k (Alg k);
      (∀ i, 2 * e ≤ i → i ≤ 2 * n → H.rank T.family ψ
        (Fin.append (extendVec ι.toRingHom z) (extendVec ι.toRingHom w)) i=0) →
      ‖extensionSum T.family ι ψ (Fin.append z w)‖≤C*residueSize k^((e:ℝ)-1/2) := by
  obtain ⟨C,p₀,bound⟩ := extensionSum_of_geometricRank H trace betti b
  refine ⟨C,p₀,?_⟩
  intro k _ _ large odd p n m T ψ size nontriv z w e pos ι cutoff
  have slice := bound k (p+m) n T.family ψ large odd size.2.2.2.2 size.2.2.2.1 nontriv k ι (Fin.append z w)
  have read : extendVec ι.toRingHom (Fin.append z w)=Fin.append (extendVec ι.toRingHom z) (extendVec ι.toRingHom w) := by
    funext i
    cases i using Fin.addCases <;> simp [extendVec,-Fin.natAdd_eq_addNat]
  have upper := (trace k (p+m) n T.family ψ odd size.2.2.2.2 ⟨b,size.2.2.2.1⟩ nontriv k ι (Fin.append z w)).1
  have est := slice.1 (2*e-1) (fun i hi ↦ by
    by_cases le : i≤2*n
    · rw [read]; exact cutoff i (by omega) le
    exact (upper i).2.2.2 (by omega))
  have expo : (((2*e-1:ℕ):ℝ)/2)=(e:ℝ)-1/2 := by
    rw [Nat.cast_sub (by omega : 1≤2*e),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    ring
  rwa [expo] at est

/-- The ordinary perverse Fourier support bound, Betti bound and trace
formula imply the entire numerical statement of `Claim.topDegreeTwists`. All degrees
from 2e through 2n are removed together, also for nonclosed fibres. -/
theorem topDegreeTwists_of_fourier (H : EtaleData) (fourier : Claim.perverseFourierInput H)
    (trace : Claim.traceAndWeights H) (betti : Claim.uniformBetti H) : Claim.topDegreeTwists := by
  intro b
  obtain ⟨d,support⟩ := fourier_ordinarySupport H fourier b
  obtain ⟨c,pos,all⟩ := topTwist_trivialBound b
  obtain ⟨M,p₀,save⟩ := topTwist_cutoffTrace H trace betti b
  let C := max c (M:ℝ)
  refine ⟨b+(2*b+1)*d,max 2 p₀,C,pos.trans_le (le_max_left ..),?_⟩
  intro k _ _ large p n m T ψ nontriv unit size finite e posE
  have arity := size.2.2.2.1.1.1
  have odd : ringChar k≠2 := ne_of_gt ((le_max_left 2 p₀).trans_lt large)
  let W (j : Fin (2*n+1)) (z : Vec (Alg k) p) :=
    {w | affineDim (T.domain z)=e ∧ H.rank T.family ψ (Fin.append z w) (2*e+j.val)≠0}
  let E (z) := ⋃ j,W j z
  have layers (j : Fin (2*n+1)) := support k p n m T ψ odd nontriv size finite e (2*e+j.val)
  have jointE : joint E=⋃ j,joint (W j) := by ext y; simp [joint,E]
  have cx : complexity (joint E) (b+(2*b+1)*d) := by
    rw [jointE]
    exact (complexity_iUnion_fin (fun j ↦ joint (W j)) (fun j ↦ (layers j).1)).enlarge
      (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega)))
  refine ⟨E,cx,?_,?_⟩
  · intro z dim
    apply topTwist_finiteUnion
    intro j
    have eq : W j z={w | H.rank T.family ψ (Fin.append z w) (2*e+j.val)≠0} := by simp [W,dim]
    rw [eq]
    rcases (layers j).2 z dim with empty | ⟨le,ds⟩
    · exact Or.inl empty
    exact Or.inr ⟨by omega,ds.trans (by exact_mod_cast (show m-((2*e+j.val)-e)≤m-e by omega))⟩
  · intro z w ι z' dim S
    have qpos : 0≤residueSize k := Nat.cast_nonneg _
    refine ⟨(all k p n m T ψ size unit z w e dim).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg qpos _)),?_⟩
    intro good
    apply (save k ((le_max_right 2 p₀).trans_lt large) odd p n m T ψ size nontriv z w e posE ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg qpos _))
    intro i lower upper
    let j : Fin (2*n+1) := ⟨i-2*e,by omega⟩
    by_contra nz
    apply good
    exact Set.mem_iUnion.mpr ⟨j,dim,by rwa [show 2*e+j.val=i by dsimp [j]; omega]⟩

/-- Cohomological dimension for each actual geometric twist fibre. -/
def TwistFibreCohomologicalDimension (H : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ),
    ringChar k≠2 → ψ≠1 → (∃ b,T.size b) → ∀ z w (e : ℕ), affineDim (T.domain z)=e →
      ∀ i>2*e,H.rank T.family ψ (Fin.append z w) i=0

/-- Geometric cohomological dimension and the top-stalk comparison on the same realization give
the saving off the constant-level locus. -/
theorem topDegreeTwists_of_componentComparison (H : EtaleData) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (dimension : TwistFibreCohomologicalDimension H)
    (generic : TopStalkGenericCoverInput H false) : Claim.topDegreeTwists := by
  intro b
  obtain ⟨d,complex⟩ := topTwist_levelComplexity b
  obtain ⟨q,detect⟩ := fourierTopPhase_of_genericCover H false generic b
  obtain ⟨c,pos,all⟩ := topTwist_trivialBound b
  obtain ⟨M,p₀,save⟩ := topTwist_cutoffTrace H trace betti b
  refine ⟨d,max (max 2 q) p₀,max c (M:ℝ),pos.trans_le (le_max_left ..),?_⟩
  intro k _ _ large p n m T ψ nontriv unit size finite e posE
  have qlt := (le_max_left (max 2 q) p₀).trans_lt large
  have odd := ne_of_gt ((le_max_left 2 q).trans_lt qlt)
  refine ⟨T.levelExceptions e,complex k p n m T size e,fun z dim ↦ T.levelExceptions_codimension size finite z dim posE,?_⟩
  intro z w ι z' dim S
  have qpos : 0≤residueSize k := Nat.cast_nonneg _
  refine ⟨(all k p n m T ψ size unit z w e dim).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg qpos _)),?_⟩
  intro good
  apply (save k ((le_max_right (max 2 q) p₀).trans_lt large) odd p n m T ψ size nontriv z w e posE ?_).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg qpos _))
  intro i lower _
  rcases lower.eq_or_lt with same | higher
  · subst i
    by_contra nz
    exact good ((T.levelExceptions_iff z' _ dim posE).mpr
      (detect k ((le_max_right 2 q).trans_lt qlt) p n m T ψ nontriv size (fun _ ↦ unit) finite z' e dim _ nz))
  exact dimension k p n m T ψ odd nontriv ⟨b,size⟩ z' _ e dim i higher

end DimensionGrowth
