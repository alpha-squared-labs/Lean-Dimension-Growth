/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.BilinearRankTwoFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.RelativeTwoRowCofactor
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.TransverseFlagQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.GeometricFlagBorderHeight

/-! The two radicals of a rank-two bilinear pencil have a simultaneous
Plücker height bound on the original kernels. The two restricted wedges
multiply to precisely the two-by-two minors of the sampled pencil. -/
public noncomputable section
open Matrix Module Height
namespace DimensionGrowth.FiveSingleLine

private abbrev Tests (n r : ℕ) := Fin (r+1) → Fin n

private theorem twoRowCofactor_height {K : Type} [Field K] [NumberField K] {n r : ℕ}
    (A : Matrix (Fin r) (Fin n) K) (G : Matrix (Fin 2) (Fin n) K)
    (sa : Function.Surjective A.mulVec) (sg : Function.Surjective (fromRows A G).mulVec) :
    let L (i : Tests n r × Tests n r) := twoRowCofactor A G i.1 i.2
    L≠0 ∧ planeHeight A.mulVecLin.ker*planeHeight (fromRows A G).mulVecLin.ker ≤
      ((r+2).factorial:ℝ)^finrank ℚ K*mulHeight L := by
  classical
  dsimp only
  let L (i : Tests n r × Tests n r) := twoRowCofactor A G i.1 i.2
  have ind {ι : Type} [Fintype ι] (T : Matrix ι (Fin n) K) (s : Function.Surjective T.mulVec) :
      LinearIndependent K T.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,T.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp s])
  obtain ⟨a,na⟩ := some_minor_ne_zero A (ind A sa)
  obtain ⟨b,nb⟩ := some_minor_ne_zero (fromRows A G) (ind _ sg)
  let c : ℝ := (r+2).factorial
  have hc : 1≤c := by
    dsimp [c]
    exact_mod_cast (Nat.factorial_pos (r+2))
  let _ : Nonempty (Fin n) := ⟨b (.inr 0)⟩
  have ne : L≠0 := by
    intro z
    let v := (Classical.arbitrary (NumberField.InfinitePlace K)).val
    have est := relativeTwoRowCofactor_local A G sg v hc (Or.inr le_rfl) a b
    change v (_ * _) ≤ c*⨆ i,v (L i) at est
    rw [z] at est
    simp only [Pi.zero_apply,map_zero,ciSup_const,mul_zero] at est
    exact (v.pos (mul_ne_zero na nb)).not_ge est
  refine ⟨ne,?_⟩
  let P (i : (Fin r → Fin n) × (Fin r ⊕ Fin 2 → Fin n)) := rowMinor A i.1*rowMinor (fromRows A G) i.2
  have raw := height_of_placeBounds P ne hc
    (fun v i ↦ relativeTwoRowCofactor_local A G sg v hc (Or.inr le_rfl) i.1 i.2)
    (fun v hv i ↦ by simpa only [one_mul] using relativeTwoRowCofactor_local A G sg v le_rfl (Or.inl hv) i.1 i.2)
  have hp : mulHeight P=mulHeight (rowMinor A)*mulHeight (rowMinor (fromRows A G)) :=
    mulHeight_fun_mul_eq (fun z ↦ na (congrFun z a)) (fun z ↦ nb (congrFun z b))
  rw [hp,NumberField.totalWeight_eq_finrank,←commonKernel_planeHeight A (ind A sa),←sumRows_kernelHeight _ sg] at raw
  exact raw

theorem pencilTests_radicalsHeight (K : Type) [Field K] [NumberField K] (n m r : ℕ) :
    ∃ C≥(1:ℝ),∀ (A : Matrix (Fin m) (Fin n) K) (W : Matrix (Fin r) (Fin n) K)
      (J : A.mulVecLin.ker →ₗ[K] (W.mulVecLin.ker →ₗ[K] K)),
      Function.Surjective A.mulVec → Function.Surjective W.mulVec → finrank K J.range=2 →
      pencilTests A W J≠0 ∧
      planeHeight (J.ker.map A.mulVecLin.ker.subtype)*planeHeight (J.flip.ker.map W.mulVecLin.ker.subtype)*
        planeHeight A.mulVecLin.ker*planeHeight W.mulVecLin.ker ≤ C*mulHeight (pencilTests A W J)^2 := by
  classical
  let price (j : ℕ) := ((j+2).factorial:ℝ)^finrank ℚ K
  have one (j) : 1≤price j := one_le_pow₀ (by exact_mod_cast (Nat.factorial_pos (j+2)))
  let d := (2:ℝ)^finrank ℚ K
  have hd : 1≤d := one_le_pow₀ (by norm_num)
  refine ⟨price m*price r*d,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one m) (one r)) hd,?_⟩
  intro A W J sa sw rank
  have ne := pencilTests_ne_of_rankTwo A W sa sw J rank
  refine ⟨ne,?_⟩
  obtain ⟨G,B,sG,sB,kG,kB,ev⟩ := bilinearRankTwo_frame A W sa sw J rank
  obtain ⟨nG,hG⟩ := twoRowCofactor_height A G sa sG
  obtain ⟨nB,hB⟩ := twoRowCofactor_height W B sw sB
  let L (i : Tests n m × Tests n m) := twoRowCofactor A G i.1 i.2
  let R (j : Tests n r × Tests n r) := twoRowCofactor W B j.1 j.2
  let P := pencilTests A W J
  let U (ij : (Tests n m × Tests n m) × (Tests n r × Tests n r)) := L ij.1*R ij.2
  let V (ij : (Tests n m × Tests n r) × (Tests n m × Tests n r)) := P ij.1*P ij.2
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
  have nv : V≠0 := fun z ↦ mul_ne_zero hk hk (congrFun z (k,k))
  have det (i j : Tests n m) (p q : Tests n r) :
      U ((i,j),(p,q))=P (i,p)*P (j,q)-P (i,q)*P (j,p) := by
    simp only [U,L,R,twoRowCofactor,P,pencilTests,ev,kernelTest,dotProduct,Fin.sum_univ_two]
    ring
  have loc (v : AbsoluteValue K ℝ) {c : ℝ} (hc : 1≤c) (cost : IsNonarchimedean v ∨ 2≤c) (s) :
      v (U s)≤c*⨆ i,v (V i) := by
    rcases s with ⟨⟨i,j⟩,p,q⟩
    rw [det]
    exact binaryChart_subBound v hc cost _ _
      (Finite.le_ciSup (fun ij ↦ v (V ij)) ((i,p),(j,q)))
      (Finite.le_ciSup (fun ij ↦ v (V ij)) ((i,q),(j,p)))
  have raw := height_of_placeBounds U nv (by norm_num : (1:ℝ)≤2)
    (fun v s ↦ loc v (by norm_num) (Or.inr le_rfl) s)
    (fun v hv s ↦ by simpa only [one_mul] using loc v le_rfl (Or.inl hv) s)
  have hu : mulHeight U=mulHeight L*mulHeight R := mulHeight_fun_mul_eq nG nB
  have hv : mulHeight V=mulHeight P*mulHeight P := mulHeight_fun_mul_eq ne ne
  rw [hu,hv,←sq,NumberField.totalWeight_eq_finrank] at raw
  rw [←kG,←kB]
  calc
    _ = (planeHeight A.mulVecLin.ker*planeHeight (fromRows A G).mulVecLin.ker)*
        (planeHeight W.mulVecLin.ker*planeHeight (fromRows W B).mulVecLin.ker) := by ring
    _ ≤ (price m*mulHeight L)*(price r*mulHeight R) :=
      mul_le_mul hG hB (mul_nonneg (mulHeight_pos _).le (mulHeight_pos _).le) (mul_nonneg (zero_le_one.trans (one m)) (zero_le_one.trans (one_le_mulHeight L)))
    _ = (price m*price r)*(mulHeight L*mulHeight R) := by ring
    _ ≤ (price m*price r)*(d*mulHeight P^2) := mul_le_mul_of_nonneg_left raw
      (mul_nonneg (zero_le_one.trans (one m)) (zero_le_one.trans (one r)))
    _ = _ := by ring

end DimensionGrowth.FiveSingleLine
