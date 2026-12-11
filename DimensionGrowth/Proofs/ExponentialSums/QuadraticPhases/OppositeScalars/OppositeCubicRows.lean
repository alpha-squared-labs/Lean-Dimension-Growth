/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicBounds
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeFrequencyLoci
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeRankStrata
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The unmasked opposite-scalar rows on the original displacement and frequency space in the
quadric-span count in effective rank at least ten. The full even sum uses the proper dual quadric
in the row space of the Hessian. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

private def displacementCost (m : ℕ) : ℕ := if Even m then 9-2*m else 7-2*m

private def costRow (n m d : ℕ) (full : Bool) : ℝ × ℕ :=
  (if full then (n:ℝ)-m/2-1 else (n:ℝ)-m/2-3/2,
    d+(n-m)+(if full then 1 else 0))

private abbrev oppositeRow (n m : ℕ) (full : Bool) := costRow n m (displacementCost m) full

private theorem oppositeRow_budget {m n : ℕ} (le : m≤n) (full : Bool) (par : full=true → Even m) :
    6*(oppositeRow n m full).1-(oppositeRow n m full).2 ≤ 5*(n:ℝ)-16 := by
  have ordinary : 7≤displacementCost m+2*m := by unfold displacementCost; split <;> omega
  cases full with
  | false =>
    have cost : (7:ℝ)≤(displacementCost m:ℝ)+2*(m:ℝ) := by exact_mod_cast ordinary
    simp only [oppositeRow,costRow,Bool.false_eq_true,ite_false,Nat.add_zero,Nat.cast_add,Nat.cast_sub le]
    linarith
  | true =>
    have exceptional : 9≤displacementCost m+2*m := by simp only [displacementCost,par rfl,ite_true]; omega
    have cost : (9:ℝ)≤(displacementCost m:ℝ)+2*(m:ℝ) := by exact_mod_cast exceptional
    simp only [oppositeRow,costRow,ite_true,Nat.cast_add,Nat.cast_one,Nat.cast_sub le]
    linarith

private theorem mappedMatrix_rank {k l : Type} [Field k] [Field l] {n : ℕ}
    (φ : k →+* l) (A : Mat k n) : (A.map φ).rank=A.rank := by
  have step (r : ℕ) : r≤(A.map φ).rank ↔ r≤A.rank := by
    rw [flagFrame_rank_iff_minor,flagFrame_rank_iff_minor]
    have det (p q : Fin r ↪ Fin n) : ((A.map φ).submatrix p q).det=φ ((A.submatrix p q).det) :=
      (φ.map_det _).symm
    simp only [det,map_ne_zero]
  exact le_antisymm ((step _).mp le_rfl) ((step _).mpr le_rfl)

private theorem mappedHessian {k l : Type} [Field k] [Field l] {n : ℕ}
    (φ : k →+* l) (F : Poly k n) (h : Vec k n) :
    hessian (map φ F) (extendVec φ h)=(hessian F h).map φ := by
  ext i j
  change eval (extendVec φ h) (pderiv i (pderiv j (map φ F)))=φ (eval h (pderiv i (pderiv j F)))
  rw [pderiv_map,pderiv_map]
  exact (MvPolynomial.map_eval ..).symm

private theorem mappedQuad {k l : Type} [Field k] [Field l] {n : ℕ}
    (φ : k →+* l) (A : Mat k n) (u : Vec k n) :
    quad (A.map φ) (extendVec φ u)=φ (quad A u) := by
  change (φ ∘ u) ⬝ᵥ A.map φ *ᵥ (φ ∘ u)=φ (u ⬝ᵥ A *ᵥ u)
  rw [φ.map_dotProduct]
  exact congrArg ((φ ∘ u) ⬝ᵥ ·) (funext fun i ↦ (φ.map_mulVec A u i).symm)

/-- An effective cubic has a nonzero Hessian at every nonzero
geometric displacement. -/
theorem positive_hessianRank_of_effective {k : Type} [Field k] [Infinite k] [NeZero (2:k)] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (essential : effective F=n) {h : Vec k n} (nh : h≠0) :
    0<(hessian F h).rank := by
  by_contra! zero
  let A := hessian F h
  have dim : finrank k A.mulVecLin.range=0 := (finrank_range_mulVecLin A).trans (Nat.eq_zero_of_le_zero zero)
  have lin := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp dim)
  have matrix : A=0 := Matrix.mulVecLin_injective (by simpa using lin)
  have kernelEq := cubicHessianMap_ker hom
  have rk : effective F+finrank k (cubicHessianMap F).ker=n := kernelEq ▸ (vertex_kernel_rank F).2
  have ker : (cubicHessianMap F).ker=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact nh (show h∈(⊥ : Submodule k (Vec k n)) from ker ▸
    (show h∈(cubicHessianMap F).ker from (cubicHessianMap_apply hom h).trans matrix))

private abbrev RankRow (n : ℕ) :=
  {a : Fin (n+1) × Bool // 0<a.1.val ∧ (a.2=true → Even a.1.val)}

private def indexedOppositeRow (n : ℕ) (cost : ℕ → ℕ) : Option (RankRow n) → ℝ × ℕ
  | none => (0,0)
  | some a => costRow n a.val.1 (cost a.val.1) a.val.2

def oppositeRankTable (n : ℕ) (cost : ℕ → ℕ) : List (ℝ × ℕ) :=
  finiteSupportTable (indexedOppositeRow n cost)

theorem oppositeRankTable_mem {n : ℕ} {cost : ℕ → ℕ} {a : ℝ × ℕ} (mem : a∈oppositeRankTable n cost) :
    a=(0,0) ∨ ∃ (m : ℕ) (full : Bool), 0<m ∧ m≤n ∧ (full=true → Even m) ∧
      a=(if full then (n:ℝ)-m/2-1 else (n:ℝ)-m/2-3/2,cost m+(n-m)+(if full then 1 else 0)) := by
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem (indexedOppositeRow n cost) a).mp mem
  rcases i with _ | i
  · exact Or.inl rfl
  · exact Or.inr ⟨_,_,i.property.1,Nat.le_of_lt_succ i.val.1.isLt,i.property.2,rfl⟩

/-- The amplitudes and geometric supports before choosing the arithmetic
scale. The cost supplied for each rank belongs to the displacement alone. -/
theorem oppositeCubic_rankRows (gauss : Claim.quadraticAndScalarSums) (n : ℕ) (cost : ℕ → ℕ)
    (cap : ∀ m≤n,cost m≤n) :
    ∃ b : ℕ, (oppositeRankTable n cost).length≤b ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k n) (ψ : AddChar k ℂ) (E : Submodule (Alg k) (Vec (Alg k) n)),
      F.IsHomogeneous 3 → effective F=n → ψ≠1 → ringChar k≠2 →
      (∀ m, codimAtLeast {h | h∉E ∧ (hessian (geometric F) h).rank=m} (cost m)) →
      rows (fun z : Vec k (n+n) ↦ if geomGrid (E:Set _) (front z) then 0 else
        scalarPiece ψ F Set.univ (fun _ _ b r ↦ r≠0 ∧ b=-r) (front z) (back z)) (oppositeRankTable n cost) b 2 := by
  classical
  choose B base using fun m : Fin (n+1) ↦ oppositeRankStrata_complexity n m
  choose C joint using fun m : Fin (n+1) ↦ oppositeFrequencyLocus_complexity n (B m)
  let D := (n+n+1) + ∑ m, C m
  let I := Option (RankRow n)
  refine ⟨(n+n)+Fintype.card I*((n+n)+D)+Fintype.card I,by simp [oppositeRankTable,finiteSupportTable,I],?_⟩
  intro k _ _ _ _ F ψ E hom essential nontriv odd ranks
  let φ := algebraMap k (Alg k)
  let G := geometric F
  have homG : G.IsHomogeneous 3 := hom.map _
  have essG : effective G=n := (effective_baseChange (E:=Alg k) F).trans essential
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  let S (m : Fin (n+1)) := {h | h∉E ∧ (hessian G h).rank=m.val}
  let row := indexedOppositeRow n cost
  let U : I → Set (Vec (Alg k) (n+n))
    | none => Set.univ
    | some a => oppositeFrequencyLocus G (S a.val.1) a.val.2
  let V (z : Vec k (n+n)) := if geomGrid (E:Set _) (front z) then 0 else
    scalarPiece ψ F Set.univ (fun _ _ b r ↦ r≠0 ∧ b=-r) (front z) (back z)
  change rows V (finiteSupportTable row) _ 2
  apply rows_of_finiteSupports row U V 2 (b:=D)
  · rintro (_ | a)
    · exact Nat.zero_le _
    · have mp := a.property.1
      have lim := cap a.val.1 (Nat.le_of_lt_succ a.val.1.isLt)
      change cost a.val.1 + (n-a.val.1.val)+(if a.val.2 then 1 else 0) ≤ n+n
      split <;> omega
  · rintro (_ | a)
    · let chart : Chart (Alg k) (n+n) := ⟨[],[]⟩
      have cx : complexity (Set.univ : Set (Vec (Alg k) (n+n))) (n+n+1) :=
        ⟨by omega,[chart],by simp,by simp [chart,Chart.bounded],by simp [chart,Chart.carrier]⟩
      exact cx.enlarge (Nat.le_add_right ..)
    · exact (joint a.val.1 (Alg k) G (S a.val.1) a.val.2 homG (base a.val.1 (Alg k) G E homG)).enlarge
        ((Finset.single_le_sum (f:=C) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a.val.1)).trans (Nat.le_add_left ..))
  · rintro (_ | a)
    · exact Or.inr ⟨Nat.zero_le _,by simp [row,indexedOppositeRow,U,affineDim_univ]⟩
    · exact oppositeFrequencyLocus_codim G homG (S a.val.1) a.property.1 (fun _ hx ↦ hx.2)
        (base a.val.1 (Alg k) G E homG) (ranks _) a.val.2
  · intro z
    have erased (hz : V z=0) : ∃ i,geomGrid (U i) z ∧ ‖V z‖ ≤ 2*residueSize k^(row i).1 := by
      exact ⟨none,Set.mem_univ _,by rw [hz]; simp [row,indexedOppositeRow]⟩
    let h : Vec k n := front z
    let l : Vec k n := back z
    let A := hessian F h
    by_cases inside : geomGrid (E:Set _) h
    · exact erased (ite_eq_left inside)
    have val : V z=scalarPiece ψ F Set.univ (fun _ _ b r ↦ r≠0 ∧ b=-r) h l := ite_eq_right inside
    obtain ⟨van,bounds⟩ := oppositeCubic_originalBounds gauss ψ nontriv odd hom h l
    by_cases compatible : l∈A.mulVecLin.range
    · obtain ⟨u,pre⟩ := compatible
      let m : Fin (n+1) := ⟨A.rank,Nat.lt_succ_of_le (by simpa using A.rank_le_width)⟩
      have mapped : hessian G (extendVec φ h)=A.map φ := mappedHessian φ F h
      have rank : (hessian G (extendVec φ h)).rank=m.val := mapped ▸ mappedMatrix_rank φ A
      have nh : extendVec φ h ≠ 0 := fun zero ↦ inside
        (show extendVec φ h∈E from (congrArg (·∈E) zero).mpr E.zero_mem)
      have pos : 0<m.val := rank ▸ positive_hessianRank_of_effective homG essG nh
      have inS : extendVec φ h ∈ S m := ⟨inside,rank⟩
      have rangeEq : (A.map φ) *ᵥ extendVec φ u=extendVec φ l := by
        change (A.map φ) *ᵥ (φ ∘ u)=φ ∘ l
        exact funext fun i ↦ (φ.map_mulVec A u i).symm.trans (congrArg φ (congrFun pre i))
      have on (full : Bool) (par : full=true → Even m.val) (level : full=true → quad A u=0) :
          geomGrid (U (some ⟨(m,full),pos,par⟩)) z := by
        refine ⟨inS,extendVec φ u,show hessian G (extendVec φ h) *ᵥ extendVec φ u = extendVec φ l from mapped ▸ rangeEq,?_⟩
        intro yes
        change quad (hessian G (extendVec φ h)) (extendVec φ u)=0
        rw [mapped,mappedQuad,level yes,map_zero]
      obtain ⟨ordinary,exceptional⟩ := bounds u pre
      by_cases test : eval h F≠0 ∨ quad A u≠0 ∨ Odd m.val
      · exact ⟨some ⟨(m,false),pos,by simp⟩,on false (by simp) (by simp),val ▸ ordinary test⟩
      · push Not at test
        obtain ⟨zero,dual,even⟩ := test
        have parity : Even m.val := by simpa using even
        refine ⟨some ⟨(m,true),pos,fun _ ↦ parity⟩,on true (fun _ ↦ parity) (fun _ ↦ dual),?_⟩
        let q := residueSize k
        have qp : 0<q := by dsimp [q,residueSize]; positivity
        rw [val,exceptional zero dual parity]
        change q^((n:ℝ)-m.val/2-2)*(q-1) ≤ 2*q^((n:ℝ)-m.val/2-1)
        calc
          _ ≤ q^((n:ℝ)-m.val/2-2)*q := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg qp.le _)
          _ = q^((n:ℝ)-m.val/2-1) := by rw [←Real.rpow_add_one qp.ne']; congr 1; ring
          _ ≤ _ := by linarith [Real.rpow_nonneg qp.le ((n:ℝ)-m.val/2-1)]
    · exact erased (val.trans (van compatible))

/-- Given the displacement rank bounds of `Claim.oppositeShifts`, the complete opposite
term off the exceptional subspace satisfies the fifth-scale budget.
The row table has a bound depending only on the ambient dimension. -/
theorem oppositeCubic_fitsFifth (gauss : Claim.quadraticAndScalarSums) (n : ℕ) (large : 9≤n) :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k n) (ψ : AddChar k ℂ) (E : Submodule (Alg k) (Vec (Alg k) n)),
      F.IsHomogeneous 3 → effective F=n → ψ≠1 → ringChar k≠2 →
      (∀ m, codimAtLeast {h | h∉E ∧ (hessian (geometric F) h).rank=m}
        (if Even m then 9-2*m else 7-2*m)) →
      fitsFifth (fun z : Vec k (n+n) ↦ if geomGrid (E:Set _) (front z) then 0 else
        scalarPiece ψ F Set.univ (fun _ _ b r ↦ r≠0 ∧ b=-r) (front z) (back z)) 2 b := by
  obtain ⟨b,len,localRows⟩ := oppositeCubic_rankRows gauss n displacementCost (fun m _ ↦ by
    unfold displacementCost; split <;> omega)
  refine ⟨b,fun k _ _ _ _ F ψ E hom ess nt odd ranks ↦ ⟨oppositeRankTable n displacementCost,len,?_,
    localRows k F ψ E hom ess nt odd ranks⟩⟩
  intro a ha
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem (indexedOppositeRow n displacementCost) a).mp ha
  rcases i with _ | i
  · change 6*0-(0:ℕ)≤5*(n:ℝ)-16
    have := (show (9:ℝ)≤n by exact_mod_cast large)
    linarith
  · exact oppositeRow_budget (Nat.le_of_lt_succ i.val.1.isLt) _ i.property.2

end DimensionGrowth
