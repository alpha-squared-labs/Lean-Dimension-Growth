/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeHessianPairs
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixNonopposite
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricFrames
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicElementary
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows

/-! The two scalar rows for a base-point-free six-output eightfold in
the original residue coordinates. The opposite row uses a uniform bound
on the original Hessian rank loci, including displacements in the free plane. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- In the ten original variables the rank-at-most-r displacement
locus has dimension at most r+2 in every odd characteristic. -/
theorem baseFreeSix_hessianRank_dimension {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]
    {F : Poly k 10} (M : NormalForms k 4 6) (model : M.hasModel F) (free : M.base=∅)
    (hom : F.IsHomogeneous 3) (r : ℕ) :
    dimAtMost {h | (hessian F h).rank≤r} ((2+r : ℕ) : ℤ) := by
  have pairs := M.baseFree_hessianPairs_dimension model free hom
  exact hessianRankLocus_of_pairs (e:=2) (affineDim_le_of_dimAtMost pairs) r

/-- The original displacement stratum of rank r costs at least 8-r
in codimension; the frequency must also belong to a space of rank r. -/
theorem baseFreeSix_oppositeCodim {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]
    {F : Poly k 10} (M : NormalForms k 4 6) (model : M.hasModel F) (free : M.base=∅)
    (hom : F.IsHomogeneous 3) (r : ℕ) :
    codimAtLeast {h | h∉(⊥ : Submodule k (Vec k 10)) ∧ (hessian F h).rank=r} (8-r) := by
  let S := {h | h∉(⊥ : Submodule k (Vec k 10)) ∧ (hessian F h).rank=r}
  refine Or.inr ⟨by omega,?_⟩
  by_cases high : 8≤r
  · rw [Nat.sub_eq_zero_of_le high,Nat.sub_zero]
    exact (affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ 10)
  have sub : S ⊆ {h | (hessian F h).rank≤r} := fun _ hh ↦ hh.2.le
  rw [show 10-(8-r)=2+r by omega]
  exact (affineDim_mono sub).trans (affineDim_le_of_dimAtMost (baseFreeSix_hessianRank_dimension M model free hom r))

private def elementaryRow (m : Fin 11) : ℝ × ℕ :=
  if m=0 then (0,0) else (10-(m.val:ℝ)/2-(if m.val=1 then 3/2 else 1),(8-m.val)+(10-m.val))

/-- Rank one uses the quadratic twist. For rank at least two the
trivial scalar estimate already pays for the entire compatible row,
including its zero dual level. -/
theorem baseFreeSix_oppositeRows :
    ∃ d : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 10) (ψ : AddChar k ℂ), F.IsHomogeneous 3 →
      geomNormal F 4 6 (fun M ↦ M.base=∅) → ψ≠1 → ringChar k≠2 →
      fitsFifth (fun z : Vec k (10+10) ↦ if front z=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 d := by
  classical
  choose B base using fun m : Fin 11 ↦ oppositeRankStrata_complexity 10 m
  choose C joint using fun m : Fin 11 ↦ oppositeFrequencyLocus_complexity 10 (B m)
  let D := 21+∑ m, C m
  refine ⟨20+Fintype.card (Fin 11)*(20+D)+Fintype.card (Fin 11),?_⟩
  intro k _ _ _ _ F ψ hom geom nt odd
  obtain ⟨M,model,free⟩ := geom
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  let G := geometric F
  let E : Submodule (Alg k) (Vec (Alg k) 10) := ⊥
  let S (m : Fin 11) := {h | h∉E ∧ (hessian G h).rank=m.val}
  let U (m : Fin 11) : Set (Vec (Alg k) 20) := if m=0 then Set.univ else oppositeFrequencyLocus G (S m) false
  let V (z : Vec k (10+10)) := if front (m:=10) (n:=10) z=0 then 0 else
    scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front (m:=10) (n:=10) z) (back z)
  have hg : G.IsHomogeneous 3 := hom.map _
  have eff := M.baseFree_effective model free hg
  apply fitsFifth_of_finiteSupports (n:=10) (b:=D) elementaryRow U V 2
  · intro m; fin_cases m <;> norm_num [elementaryRow,Fin.reduceFinMk]
  · intro m; fin_cases m <;> decide
  · intro m
    by_cases zero : m=0
    · let whole : Chart (Alg k) 20 := ⟨[],[]⟩
      have cx : complexity (Set.univ : Set (Vec (Alg k) 20)) 21 :=
        ⟨by decide,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
      rw [show U m=Set.univ from ite_eq_left zero]
      exact cx.enlarge (Nat.le_add_right ..)
    · rw [show U m=oppositeFrequencyLocus G (S m) false from ite_eq_right zero]
      exact (joint m (Alg k) G (S m) false hg (base m (Alg k) G E hg)).enlarge
        ((Finset.single_le_sum (f:=C) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)).trans (Nat.le_add_left ..))
  · intro m
    by_cases zero : m=0
    · simpa [U,elementaryRow,zero,affineDim_univ] using
        (show codimAtLeast (Set.univ : Set (Vec (Alg k) 20)) 0 from Or.inr ⟨by decide,by simp [affineDim_univ]⟩)
    · have pos : 0<m.val := Nat.pos_of_ne_zero (fun h ↦ zero (Fin.ext h))
      simpa only [U,elementaryRow,zero,ite_false,Bool.false_eq_true,Nat.add_zero] using
        oppositeFrequencyLocus_codim G hg (S m) pos (fun _ hz ↦ hz.2) (base m (Alg k) G E hg)
          (baseFreeSix_oppositeCodim M model free hg m.val) false
  · intro z
    have erased (eq : V z=0) : ∃ m, geomGrid (U m) z ∧ ‖V z‖≤2*residueSize k^(elementaryRow m).1 := by
      refine ⟨0,?_,?_⟩
      · simp [U,geomGrid]
      · simp [eq,elementaryRow]
    let h : Vec k 10 := front z
    let l : Vec k 10 := back z
    by_cases zero : h=0
    · exact erased (ite_eq_left zero)
    let A := hessian F h
    have val : V z=scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) h l := ite_eq_right zero
    obtain ⟨van,amp⟩ := oppositeCubic_elementaryBounds ψ nt odd hom h l
    by_cases hit : l∈A.mulVecLin.range
    · obtain ⟨u,pre⟩ := hit
      let m : Fin 11 := ⟨A.rank,Nat.lt_succ_of_le (by simpa using A.rank_le_width)⟩
      have mapped : hessian G (extendVec φ h)=A.map φ := mappedHessian φ F h
      have rank : (hessian G (extendVec φ h)).rank=m.val := mapped ▸ mappedMatrix_rank φ A
      have nh : extendVec φ h≠0 := fun mem ↦ zero (funext fun j ↦ φ.injective
        ((congrFun mem j).trans φ.map_zero.symm))
      have pos : 0<m.val := rank ▸ positive_hessianRank_of_effective hg eff nh
      have mz : m≠0 := fun eq ↦ (Nat.ne_of_gt pos) (congrArg Fin.val eq)
      have on : extendVec φ h∈S m := ⟨nh,rank⟩
      have image : hessian G (extendVec φ h) *ᵥ extendVec φ u=extendVec φ l := by
        rw [mapped]
        exact funext fun i ↦ (φ.map_mulVec A u i).symm.trans (congrArg φ (congrFun pre i))
      refine ⟨m,?_,?_⟩
      · change extendVec φ z∈U m
        rw [show U m=oppositeFrequencyLocus G (S m) false from ite_eq_right mz]
        exact ⟨on,extendVec φ u,image,by simp⟩
      · rw [val]
        simpa only [elementaryRow,mz,ite_false,Nat.cast_ofNat] using amp
    · exact erased (val.trans (van hit))

/-- Both scalar tables on the original twenty coordinates in any
residue field of characteristic greater than three. Their uniform
complexities precede the field, cubic and additive character. -/
theorem baseFreeSix_scalarRows :
    ∃ (C : ℝ) (b d : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 10) (ψ : AddChar k ℂ), F.IsHomogeneous 3 →
      geomNormal F 4 6 (fun M ↦ M.base=∅) → ψ≠1 → ringChar k≠2 →
      fitsFifth (fun z : Vec k (10+10) ↦
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b ∧
      fitsFifth (fun z : Vec k (10+10) ↦ if front z=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 d := by
  obtain ⟨C,b,pos,ordinary⟩ := baseFreeSix_nonopposite_fitsFifth
  obtain ⟨d,opposite⟩ := baseFreeSix_oppositeRows
  refine ⟨C,b,d,pos,?_⟩
  intro k _ _ _ _ F ψ hom geom nontriv odd
  obtain ⟨e,J,N,H,G,empty,_,_,output,form⟩ := NormalForms.baseFree_rationalFrame geom
  exact ⟨ordinary k F e N H G empty output form ψ nontriv,opposite k F ψ hom geom nontriv odd⟩

end DimensionGrowth
