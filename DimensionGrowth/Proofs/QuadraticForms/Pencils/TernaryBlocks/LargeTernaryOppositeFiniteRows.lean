/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOppositeGeometry
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySingleTransform
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLowRank
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.TwoOutputMoment
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightTangentBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeilBound
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeRows

/-! Opposite scalars in the original finite residue field for the ternary
block of the count for a large ternary quadratic block. The geometric rank table is tested on the base
change of the very same polynomial and binary output map. -/

public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] {m : ℕ}

private def largeTernaryEquation (M : Mat k m) (B : Fin m → Poly k 3) (c : Poly k 3) : Poly k (m+3) :=
  X (Fin.natAdd m 0) * rename (Fin.castAdd 3) (MovingEightPair.quadPoly M) +
    ∑ i, rename (Fin.natAdd m) (B i) * X (Fin.castAdd 3 i) + rename (Fin.natAdd m) c

private theorem largeTernaryEquation_hom (M : Mat k m) {B : Fin m → Poly k 3}
    (bh : ∀ i,(B i).IsHomogeneous 2) {c : Poly k 3} (ch : c.IsHomogeneous 3) :
    (largeTernaryEquation M B c).IsHomogeneous 3 :=
  (((isHomogeneous_X k _).mul (MovingEightPair.quadPoly_hom M).rename_isHomogeneous).add
    (IsHomogeneous.sum _ _ _ fun i _ ↦ (bh i).rename_isHomogeneous.mul (isHomogeneous_X k _))).add ch.rename_isHomogeneous

private theorem largeTernaryEquation_eval (M : Mat k m) (B : Fin m → Poly k 3) (c : Poly k 3)
    (x : Vec k m) (t : Vec k 3) :
    eval (Fin.append x t) (largeTernaryEquation M B c) = quadricZeroCentreModel M B (fun s ↦ eval s c) x t := by
  simp only [largeTernaryEquation,map_add,map_mul,map_sum,eval_X,eval_rename,Function.comp_def,
    Fin.append_left,Fin.append_right,MovingEightPair.quadPoly_eval]
  rfl

private theorem largeTernary_restrict_map {E : Type} [Field E] (ι : k →+* E) (B : Fin m → Poly k 3) :
    (fun i ↦ MvPolynomial.map ι (quadricZeroCentreRestriction B i)) =
      quadricZeroCentreRestriction (fun i ↦ MvPolynomial.map ι (B i)) := by
  have tail : ((flagTailLift (k:=k) (b:=2)).toMatrix'.map ι).mulVecLin = flagTailLift := by
    apply LinearMap.toMatrix'.injective
    rw [Matrix.toMatrix'_mulVecLin]
    ext i j
    cases i using Fin.cases with
    | zero => simp [LinearMap.toMatrix',flagTailLift]
    | succ i => simp [LinearMap.toMatrix',flagTailLift,Pi.single_apply]
  funext i
  rw [quadricZeroCentreRestriction,linearPullback_baseChange,tail]
  rfl

/-- A ground-field normalized equation of degree three and its two
independent tail outputs retain their explicit polynomial formulas over
the algebraic closure, including at non-rational parameter values. -/
theorem largeTernary_geometricModel [Fintype k] (size : 3 ≤ Fintype.card k)
    {G : Poly k (m+3)} (gh : G.IsHomogeneous 3) (M : Mat k m)
    (B : Fin m → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (rank : 2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (model : ∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) :
    let ι := algebraMap k (Alg k)
    let B' := fun i ↦ MvPolynomial.map ι (B i)
    2 ≤ finrank (Alg k) (Submodule.span (Alg k) (Set.range (quadricZeroCentreRestriction B'))) ∧
      ∀ x t, eval (Fin.append x t) (geometric G) =
        quadricZeroCentreModel (M.map ι) B' (fun z ↦ eval z (geometric c)) x t := by
  intro ι B'
  have eq : G = largeTernaryEquation M B c := by
    apply gh.funext_of_le_card (largeTernaryEquation_hom M bh ch) _ (by rw [Cardinal.mk_fintype]; exact_mod_cast size)
    intro z
    rw [← Fin.append_castAdd_natAdd (f:=z)]
    exact (model _ _).trans (largeTernaryEquation_eval ..).symm
  have columns := binaryMomentRows_extensionRank ι (quadricZeroCentreRestriction B) (binaryMomentRows_rank _ (fun i ↦ homogeneous_linearPullback _ (bh i)) rank)
  rw [largeTernary_restrict_map ι B] at columns
  have cap := quadricZeroCentre_binaryColumn_rank (quadricZeroCentreRestriction B')
  rw [finrank_range_mulVecLin] at cap
  refine ⟨columns.trans cap,?_⟩
  intro x t
  have mapped : MvPolynomial.map ι (largeTernaryEquation M B c) =
      largeTernaryEquation (M.map ι) B' (geometric c) := by
    simp [largeTernaryEquation,MovingEightPair.quadPoly,B',geometric,MvPolynomial.map_rename,ι]
  exact (congrArg (eval (Fin.append x t)) ((congrArg (MvPolynomial.map ι) eq).trans mapped)).trans
    (largeTernaryEquation_eval ..)

/-- Both displacement estimates for the actual geometric base change
of a normalized residue-field equation. The hyperplane is geometric. -/
theorem largeTernary_residueGeometry_of_six [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    (hm : 6 ≤ m) (size : 3 ≤ Fintype.card k) {G : Poly k (m+3)} (gh : G.IsHomogeneous 3)
    (M : Mat k m) (sym : M.IsSymm) (det : M.det ≠ 0) (B : Fin m → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (rank : 2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (model : ∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) :
    (∀ r,codimAtLeast {h | (hessian (geometric G) h).rank=r} (MovingEightOpposite.shiftCost r)) ∧
      ∀ J : Submodule (Alg k) (Vec (Alg k) (m+3)), finrank (Alg k) J+1=m+3 →
        codimAtLeast {h | ∀ x∈J,eval (x+h) (geometric G)=eval x (geometric G)} 5 := by
  let ι := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (3:k))⟩
  obtain ⟨ind,form⟩ := largeTernary_geometricModel size gh M B bh c ch rank model
  exact largeTernary_oppositeGeometry_of_six hm (gh.map ι) (M.map ι) (sym.map _) (fun h ↦ (map_ne_zero ι).mpr det ((ι.map_det M).trans h))
    _ (fun i ↦ (bh i).map ι) _ (ch.map ι) ind form

/-- Unmasked opposite-scalar rows on all original finite-field
coordinates, with every geometric vertex restored. Only genuine
vertex displacements are omitted. -/
theorem largeTernary_opposite_original_fitsFifth_of_six (m n : ℕ) (hm : 6 ≤ m)
    (gauss : Claim.quadraticAndScalarSums := quadraticAndScalarSums_proved) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n) (ψ : AddChar k ℂ),
      3 < ringChar k → geoForm 3 F → ψ ≠ 1 → effective F=m+3 → ternaryBlock F m false →
      fitsFifth (fun z : Vec k (n+n) ↦ if front z∈vertex F then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 D := by
  obtain ⟨d,len,rows⟩ := oppositeCubic_rankRows gauss (m+3) MovingEightOpposite.shiftCost
    (fun r _ ↦ by unfold MovingEightOpposite.shiftCost; split_ifs <;> omega)
  obtain ⟨D,lift⟩ := fitsFifth_scalarPiece_surjectivePullback (m+3) n d
  refine ⟨D,?_⟩
  intro k _ _ F ψ char geo nt eff shape
  have size : 3≤Fintype.card k := char.le.trans (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have nz (i : ℕ) (pos : 0 < i) (bound : i≤3) : (i:k)≠0 := fun van ↦
    (bound.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec k i).mp van))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  obtain ⟨G,L,J,M,B,c,split,poly,g,full,sym,det,bh,ch,ind,form⟩ := largeTernary_residueFrame size geo eff shape
  have sur : Function.Surjective L := fun x ↦ ⟨J x,split x⟩
  have geom := (largeTernary_residueGeometry_of_six hm size g.1 M sym det B bh c ch ind form).1
  let V := (⊥ : Submodule (Alg k) (Vec (Alg k) (m+3)))
  have costs (r : ℕ) : codimAtLeast {h | h∉V ∧ (hessian (geometric G) h).rank=r} (MovingEightOpposite.shiftCost r) := by
    have sub : {h | h∉V ∧ (hessian (geometric G) h).rank=r} ⊆ {h | (hessian (geometric G) h).rank=r} :=
      fun _ h ↦ h.2
    rcases geom r with empty | ⟨bound,dim⟩
    · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ sub))
    · exact Or.inr ⟨bound,(affineDim_mono sub).trans dim⟩
  let E := ({0} : Set (Vec k (m+3)))
  let keep := fun (_ _ : Vec k (m+3)) (a r : k) ↦ r≠0 ∧ a= -r
  have away (x : Vec k (m+3)) : geomGrid (V:Set _) x ↔ x=0 := by
    change extendVec (algebraMap k (Alg k)) x=0 ↔ x=0
    simp [extendVec,funext_iff]
  have fifth : fitsFifth (fun z ↦ if front z∈E then 0 else
      scalarPiece ψ G Set.univ keep (front z) (back z)) 2 d := by
    refine ⟨_,len,?_,?_⟩
    · intro a mem
      rcases oppositeRankTable_mem mem with rfl | ⟨r,f,pos,le,par,rfl⟩
      · simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero]
        have wide : (6:ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have ord : 7 ≤ MovingEightOpposite.shiftCost r + 2*r := by unfold MovingEightOpposite.shiftCost; split_ifs <;> omega
      cases f with
      | false =>
        have cost : (7:ℝ) ≤ (MovingEightOpposite.shiftCost r:ℝ)+2*(r:ℝ) := by exact_mod_cast ord
        simp only [Bool.false_eq_true,ite_false,Nat.add_zero,Nat.cast_add,Nat.cast_sub le,Nat.cast_ofNat]
        linarith
      | true =>
        obtain ⟨j,ev⟩ := par rfl
        have extra : 9 ≤ MovingEightOpposite.shiftCost r + 2*r := by unfold MovingEightOpposite.shiftCost; split_ifs <;> omega
        have cost : (9:ℝ) ≤ (MovingEightOpposite.shiftCost r:ℝ)+2*(r:ℝ) := by exact_mod_cast extra
        simp only [ite_true,Nat.cast_add,Nat.cast_one,Nat.cast_sub le,Nat.cast_ofNat]
        linarith
    · simpa only [E,Set.mem_singleton_iff,away,keep] using rows k G ψ V g.1 full nt (by omega) costs
  have lifted := lift k L sur ψ nt G Set.univ E keep 2 (by norm_num) fifth
  rw [surjectiveQuotient_vertex_of_effective L sur G poly eff]
  simpa only [E,Set.mem_singleton_iff,SetLike.mem_coe,LinearMap.mem_ker,Set.preimage_univ,keep,poly] using lifted

/-- The geometric displacement bounds for the widths of the count for a large ternary quadratic block. -/
theorem largeTernary_residueGeometry [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    (hm : 7 ≤ m) (size : 3 ≤ Fintype.card k) {G : Poly k (m+3)} (gh : G.IsHomogeneous 3)
    (M : Mat k m) (sym : M.IsSymm) (det : M.det ≠ 0) (B : Fin m → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (rank : 2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (model : ∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) :
    (∀ r,codimAtLeast {h | (hessian (geometric G) h).rank=r} (MovingEightOpposite.shiftCost r)) ∧
      ∀ J : Submodule (Alg k) (Vec (Alg k) (m+3)), finrank (Alg k) J+1=m+3 →
        codimAtLeast {h | ∀ x∈J,eval (x+h) (geometric G)=eval x (geometric G)} 5 :=
  largeTernary_residueGeometry_of_six (by omega) size gh M sym det B bh c ch rank model

/-- The opposite-scalar table for the widths of the count for a large ternary quadratic block. -/
theorem largeTernary_opposite_original_fitsFifth (m n : ℕ) (hm : 7 ≤ m) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n) (ψ : AddChar k ℂ),
      3 < ringChar k → geoForm 3 F → ψ ≠ 1 → effective F=m+3 → ternaryBlock F m false →
      fitsFifth (fun z : Vec k (n+n) ↦ if front z∈vertex F then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 D :=
  largeTernary_opposite_original_fitsFifth_of_six m n (by omega)

end DimensionGrowth
