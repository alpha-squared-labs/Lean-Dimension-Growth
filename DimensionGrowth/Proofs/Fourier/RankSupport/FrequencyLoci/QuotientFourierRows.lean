/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourier
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFrequencySupports
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Poisson row tables for an effective quotient.
Each kernel direction adds one to both the amplitude exponent and the
codimension of its Fourier support. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The first row accounts for the zero transform off the dual image. -/
@[expose] def quotientFrequencyTable (r : ℕ) (table : List (ℝ × ℕ)) : List (ℝ × ℕ) :=
  (-16,0)::table.map (fun a ↦ (a.1+r,a.2+r))

/-- Lift the specified finite table to the original coordinates, with a
complexity bound chosen before the field, projection and both functions. -/
theorem quotientFrequency_rows (m n b : ℕ) : ∃ b' ≥ b+1, ∀ (k : Type) [Field k] [Fintype k]
    (L : Vec k n →ₗ[k] Vec k m) (D : Vec k m →ₗ[k] Vec k n), Function.Surjective L →
    ∀ (C : ℝ) (G : Vec k (m+m) → ℂ) (W : Vec k (n+n) → ℂ) (table : List (ℝ × ℕ)), 0 ≤ C → rows G table b C →
    (∀ h v, W (Fin.append h (D v)) = (Fintype.card k:ℂ)^(n-m)*G (Fin.append (L h) v)) →
    (∀ h l, l ∉ LinearMap.range D → W (Fin.append h l)=0) → rows W (quotientFrequencyTable (n-m) table) b' C := by
  classical
  let r := n-m
  obtain ⟨d,supports⟩ := quotientFrequency_geometricSupports m n b
  let d' := d+(n+n)+b+2
  refine ⟨d',by dsimp [d']; omega,?_⟩
  intro k _ _ L D onto C G W table nonneg ⟨S,classes,bound⟩ on off
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  obtain ⟨lift,geom,grid⟩ := supports k L R D (fun y ↦ DFunLike.congr_fun right y)
  let zeroRow : ℝ × ℕ := (-16,0)
  let up (a : ℝ × ℕ) : ℝ × ℕ := (a.1+r,a.2+r)
  let down (a : ℝ × ℕ) : ℝ × ℕ := (a.1-r,a.2-r)
  have undo (a) : down (up a)=a := by simp [up,down]
  let T (a : ℝ × ℕ) : Set (Vec (Alg k) (n+n)) := if a=zeroRow then Set.univ else lift (S (down a))
  have full : T zeroRow=Set.univ := by simp [T]
  have fullBound : complexity (T zeroRow) d' ∧ codimAtLeast (T zeroRow) zeroRow.2 := by
    rw [full]
    let X : Chart (Alg k) (n+n) := ⟨[],[]⟩
    exact ⟨⟨by dsimp [d']; omega,[X],by simp [d'],by simp [X,Chart.bounded],by simp [X,Chart.carrier]⟩,
      Or.inr ⟨Nat.zero_le _,by change affineDim (Set.univ : Set (Vec (Alg k) (n+n))) ≤ ↑((n+n)-0); rw [Nat.sub_zero,affineDim_univ]⟩⟩
  change rows W (zeroRow::table.map up) d' C
  refine ⟨T,?_,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | mem
    · exact fullBound
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    by_cases collision : up e=zeroRow
    · exact collision ▸ fullBound
    obtain ⟨complex,dim⟩ := geom (S e) e.2 (classes e he).1 (classes e he).2
    simp only [T,collision,ite_false,undo]
    exact ⟨complex.enlarge (by dsimp [d']; omega),dim⟩
  · intro z
    let h : Vec k n := front z
    let l : Vec k n := back z
    have ord : Fin.append h l=z := Fin.append_castAdd_natAdd
    by_cases good : l∈LinearMap.range D
    · obtain ⟨v,eq⟩ := good
      obtain ⟨e,he,mem,estimate⟩ := bound (Fin.append (L h) v)
      have eval : W z=(Fintype.card k:ℂ)^r*G (Fin.append (L h) v) := by simpa only [eq,ord,r] using on h v
      refine ⟨up e,List.mem_cons_of_mem _ (List.mem_map_of_mem he),?_,?_⟩
      · by_cases collision : up e=zeroRow
        · rw [collision,full]; exact Set.mem_univ _
        simp only [T,collision,ite_false,undo]
        simpa only [eq,ord,geomGrid] using grid (S e) h v mem
      · have pos : 0 < residueSize k := by unfold residueSize; positivity
        rw [eval,norm_mul,norm_pow,Complex.norm_natCast]
        change residueSize k^r*_ ≤ C*(residueSize k)^(e.1+r)
        rw [Real.rpow_add pos,Real.rpow_natCast]
        calc
          _ ≤ (residueSize k)^r*(C*(residueSize k)^e.1) := mul_le_mul_of_nonneg_left estimate (pow_nonneg pos.le _)
          _ = _ := by ring
    · refine ⟨zeroRow,List.mem_cons_self,full ▸ Set.mem_univ _,?_⟩
      rw [←ord,off h l good,norm_zero]
      exact mul_nonneg nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The fifth-scale exponent test is invariant under lifting a row. -/
theorem fitsFifth_quotientPullback (m n b : ℕ) : ∃ b', ∀ (k : Type) [Field k] [Fintype k]
    (L : Vec k n →ₗ[k] Vec k m) (D : Vec k m →ₗ[k] Vec k n), Function.Surjective L →
    ∀ (C : ℝ) (G : Vec k (m+m) → ℂ) (W : Vec k (n+n) → ℂ), 0 ≤ C → fitsFifth G C b →
    (∀ h v, W (Fin.append h (D v)) = (Fintype.card k:ℂ)^(n-m)*G (Fin.append (L h) v)) →
    (∀ h l, l ∉ LinearMap.range D → W (Fin.append h l)=0) → fitsFifth W C b' := by
  obtain ⟨b',hb,lift⟩ := quotientFrequency_rows m n b
  refine ⟨b',?_⟩
  intro k _ _ L D onto C G W pos ⟨table,len,exps,rows⟩ on off
  refine ⟨quotientFrequencyTable (n-m) table,by simpa [quotientFrequencyTable] using (by omega : table.length+1≤b'),
    ?_,lift k L D onto C G W table pos rows on off⟩
  have total := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
  have eq : (m:ℝ)+(n-m:ℕ)=n := by exact_mod_cast (show m+(n-m)=n by omega)
  intro a ha
  rcases List.mem_cons.mp ha with rfl | mem
  · norm_num; linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  push_cast
  linarith [exps e he]

/-- The nonopposite scalar transform with an arbitrary exceptional set
of displacements. Endpoint masks and shifts are both evaluated through
the original residue map. -/
theorem fitsFifth_scalarPiece_surjectivePullback (m n b : ℕ) : ∃ b', ∀ (k : Type) [Field k] [Fintype k]
    (L : Vec k n →ₗ[k] Vec k m), Function.Surjective L → ∀ (ψ : AddChar k ℂ), ψ≠1 →
    ∀ (G : Poly k m) (S E : Set (Vec k m)) [DecidablePred (·∈E)] (keep : Vec k m → Vec k m → k → k → Prop) (C : ℝ),
    0 ≤ C → fitsFifth (fun z ↦ if front z ∈ E then 0 else scalarPiece ψ G S keep (front z) (back z)) C b →
    fitsFifth (fun z ↦ if L (front z) ∈ E then 0 else
      scalarPiece ψ (linearPullback L G) (L ⁻¹' S) (fun h x ↦ keep (L h) (L x)) (front z) (back z)) C b' := by
  classical
  obtain ⟨b',lift⟩ := fitsFifth_quotientPullback m n b
  refine ⟨b',?_⟩
  intro k _ _ L onto ψ nontriv G S E _ keep C nonneg table
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (y) : L (R y)=y := DFunLike.congr_fun right y
  have total := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
  have rk : finrank k L.ker=n-m := by omega
  have head {s t : ℕ} (x : Vec k s) (y : Vec k t) : front (Fin.append x y)=x := funext fun i ↦ Fin.append_left ..
  have tail {s t : ℕ} (x : Vec k s) (y : Vec k t) : back (Fin.append x y)=y := funext fun i ↦ Fin.append_right ..
  apply lift k L (quotientFourierFrequency L) onto C _ _ nonneg table
  · intro h v
    simp only [head,tail]
    by_cases mask : L h∈E
    · simp [mask]
    simp only [mask,ite_false]
    have eq := scalarPiece_surjectivePullback ψ nontriv L R split G S keep h (quotientFourierFrequency L v)
    simp only [quotientFourierFrequency_section L R split v,rk] at eq
    exact eq.1 trivial
  · intro h l outside
    simp only [head,tail]
    by_cases mask : L h∈E
    · simp [mask]
    simp only [mask,ite_false]
    exact (scalarPiece_surjectivePullback ψ nontriv L R split G S keep h l).2 (fun eq ↦ outside ⟨_,eq⟩)

end DimensionGrowth
