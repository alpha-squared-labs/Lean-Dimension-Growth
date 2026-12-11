/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryDegreeSupports
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTraceBounds
import all DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistFourierBound
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistExceptionalLocus

/-! The actual residue-field double endpoint trace in five ternary
outputs. All degrees above four join the codimension-six exceptional
set using ordinary Fourier support and the elementary dimension bound
for the entire trace. -/

public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth

private theorem weakenCodim {k : Type} [Field k] {n i j : ℕ} {S : Set (Vec k n)}
    (h : codimAtLeast S i) (le : j≤ i) : codimAtLeast S j := by
  rcases h with empty|⟨size,dim⟩
  · exact Or.inl empty
  · exact Or.inr ⟨le.trans size,dim.trans (by exact_mod_cast Nat.sub_le_sub_left le n)⟩

/-- In the original eight base and eight twisting frequencies, the
trace on a two-dimensional fibre is O(q), O(q^{3/2}) on a set of
codimension at least four, and O(q²) on a set of codimension at least
six. A fibre of dimension e has the elementary O(q^e) bound. -/
theorem fiveTernary_traceBounds (A : EtaleData) (fourier : Claim.fourierSupport A)
    (trace : Claim.traceAndWeights A) (betti : Claim.uniformBetti A) :
    ∃ (C : ℝ) (b p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], p₀<ringChar k →
      ∀ (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5), (∀ j,M.outputs j=geometric (H.outputs j)) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ∃ S₃ S₄ : Set (Vec (Alg k) (8+8)),
        complexity S₃ b ∧ codimAtLeast S₃ 4 ∧ complexity S₄ b ∧ codimAtLeast S₄ 6 ∧
        ∀ (z : Vec k (3+5)) (w : Vec k (5+3)), let ι := algebraMap k (Alg k)
          let X := twoEndpointFiber M (front (extendVec ι z)) (back (extendVec ι z))
          let V := ‖twoEndpointTrace H M ψ z w‖
          (∀ e : ℕ,affineDim X=e → V≤C*residueSize k^e) ∧
          (affineDim X=2 → ¬geomGrid S₄ (Fin.append z w) →
            V≤C*residueSize k^(3/2:ℝ) ∧ (¬geomGrid S₃ (Fin.append z w) → V≤C*residueSize k)) := by
  obtain ⟨B,b,p,main⟩ := fiveTernary_doubleDegreeSupports A fourier
  obtain ⟨d,p',four⟩ := fourier B
  obtain ⟨c,cp,all⟩ := topTwist_trivialBound B
  obtain ⟨t,p'',cut⟩ := extensionSum_of_geometricRank A trace betti B
  let C := max c (t:ℝ)
  let N := 16+7*max b d
  refine ⟨C,N,max (max p p') (max p'' 2),cp.trans_le (le_max_left ..),?_⟩
  intro k _ _ _ large H M defn ψ nt
  have hp : p<ringChar k := lt_of_le_of_lt ((le_max_left ..).trans (le_max_left ..)) large
  have hp' : p'<ringChar k := lt_of_le_of_lt ((le_max_right ..).trans (le_max_left ..)) large
  have hp'' : p''<ringChar k := lt_of_le_of_lt ((le_max_left ..).trans (le_max_right ..)) large
  have odd : ringChar k≠2 := ne_of_gt (lt_of_le_of_lt ((le_max_right ..).trans (le_max_right ..)) large)
  let ι := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  obtain ⟨T,size,finite,unit,domain,_,formula,cs₃,co₃,cs₄,co₄⟩ := main k hp H M defn ψ nt
  let V := fiveTernaryDoubleDegreeSupport A T ψ
  let U (j : Fin 7) := joint (V (4+j.val))
  have support (i : ℕ) := four k hp' _ _ _ T ψ nt size (fun _ ↦ unit) finite 2 i
  have layer (j : Fin 7) : complexity (U j) (max b d) ∧ codimAtLeast (U j) 6 := by
    by_cases first : j.val=0
    · simpa only [U,V,first,add_zero] using And.intro (cs₄.enlarge (le_max_left b d)) co₄
    let i := 4+j.val
    let E := V i
    have cx : complexity (joint E) d := (support i).1
    have grade (y : Vec (Alg k) (3+5)) (h : (E y).Nonempty) : affineDim (twoEndpointFiber M (front y) (back y))=2 :=
      (congrArg affineDim (domain y)).symm.trans h.choose_spec.1
    have extra (y : Vec (Alg k) (3+5)) (h : (E y).Nonempty) : codimAtLeast (E y) 3 := by
      have dim : affineDim (T.domain y)=(2:ℕ) := h.choose_spec.1
      have eq : E y={w | A.rank T.family ψ (Fin.append y w) i≠0} := by ext;exact and_iff_right dim
      rw [eq]
      exact weakenCodim ((support i).2 y dim).1 (by dsimp [i];omega)
    exact ⟨cx.enlarge (le_max_right ..),fiveTernary_degreeFour_jointCodim M E cx grade
      (fun y h ↦ weakenCodim (extra y h) (by decide)) (fun y h _ ↦ extra y h)⟩
  let S₃ := joint (V 3)
  let S₄ := ⋃ j,U j
  have cx₄ := complexity_iUnion_fin U (fun j ↦ (layer j).1)
  have cod₄ := topTwist_finiteUnion U (fun j ↦ (layer j).2)
  refine ⟨S₃,S₄,cs₃.enlarge (by dsimp [N];omega),co₃,cx₄.enlarge (by dsimp [N];omega),cod₄,?_⟩
  intro z w
  let Z := extendVec ι z
  let W := extendVec ι w
  have joined {m n : ℕ} (x : Vec k m) (y : Vec k n) :
      extendVec ι (Fin.append x y)=Fin.append (extendVec ι x) (extendVec ι y) := by
    funext j;cases j using Fin.addCases <;> simp [extendVec,-Fin.natAdd_eq_addNat]
  have slice (S : Vec (Alg k) (3+5) → Set (Vec (Alg k) (5+3))) :
      geomGrid (joint S) (Fin.append z w) ↔ W∈S Z := by
    change back (extendVec ι (Fin.append z w))∈S (front (extendVec ι (Fin.append z w))) ↔ _
    rw [joined,show back (Fin.append Z W)=W from funext (Fin.append_right Z W),
      show front (Fin.append Z W)=Z from funext (Fin.append_left Z W)]
  constructor
  · intro e dim
    have h : affineDim (T.domain Z)=e := (congrArg affineDim (domain Z)).trans dim
    rw [←formula]
    exact (all k _ _ _ T ψ size unit z w e h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by dsimp [residueSize];positivity))
  · intro dim off
    have fibreDim : affineDim (T.domain Z)=(2:ℕ) := (congrArg affineDim (domain Z)).trans dim
    have rank (i : ℕ) (low : 4≤ i) : A.rank T.family ψ (Fin.append Z W) i=0 := by
      by_cases lim : i ≤ 10
      · by_contra nz
        let j : Fin 7 := ⟨i-4,by omega⟩
        have index : 4+j.val=i := by dsimp [j];omega
        apply off
        apply Set.mem_iUnion.mpr
        refine ⟨j,(slice _).mpr ?_⟩
        change affineDim (T.domain Z)=(2:ℕ) ∧ A.rank T.family ψ (Fin.append Z W) (4+j.val)≠0
        exact ⟨fibreDim,index ▸ nz⟩
      · have van := ((trace k _ _ T.family ψ odd size.2.2.2.2 ⟨B,size.2.2.2.1⟩ nt k
          (Algebra.ofId k (Alg k)) (Fin.append z w)).1 i).2.2.2 (by omega)
        change A.rank T.family ψ (extendVec ι (Fin.append z w)) i=0 at van
        rwa [joined] at van
    have original := (cut k _ _ T.family ψ hp'' odd size.2.2.2.2 size.2.2.2.1 nt k (Algebra.ofId k (Alg k)) (Fin.append z w)).1
    have bound (u : ℕ) (kill : ∀ i>u,A.rank T.family ψ (Fin.append Z W) i=0) :
        ‖twoEndpointTrace H M ψ z w‖≤C*residueSize k^((u:ℝ)/2) := by
      rw [←formula]
      exact (original u (fun i hi ↦ by
        change A.rank T.family ψ (extendVec ι (Fin.append z w)) i=0
        rw [joined];exact kill i hi)).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    refine ⟨by simpa using bound 3 (fun i hi ↦ rank i (by omega)),?_⟩
    intro off₃
    have h : A.rank T.family ψ (Fin.append Z W) 3=0 := by
      by_contra nz
      exact off₃ ((slice _).mpr ⟨fibreDim,nz⟩)
    have val := bound 2 (fun i hi ↦ by
      rcases (by omega : i=3 ∨ 4≤ i) with rfl|le
      · exact h
      · exact rank _ le)
    norm_num at val
    exact val

end DimensionGrowth
