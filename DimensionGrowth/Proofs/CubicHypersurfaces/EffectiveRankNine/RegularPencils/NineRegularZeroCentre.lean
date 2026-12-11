/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularNonzeroOutputRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularZeroOutputRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularZeroRadicalShift
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOriginalRows
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroRankOneAllOutputs
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal

/-! The aggregate over all nonopposite scalar pairs whose translated
centre has zero first normal coordinate, in the original nine variables. -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem standardZeroCentre_eq {k : Type} [Field k] [Fintype k] {N : ℕ}
    (F : Poly k (N+3)) (ψ : AddChar k ℂ) (h w : Vec k (N+3)) :
    scalarPiece ψ F {x | (back (m:=N) x) 0≠0} (largeTernaryZeroScalars fun x ↦ (back (m:=N) x) 0) h w =
      if (back (m:=N) h) 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun _ ↦ True)
        {t : Vec k 3 | t 0≠0} ψ (front h) (front w) (back h) (back w) := by
  let p : Vec k 3 := back h
  let d : Vec k N := front h
  let v : Vec k N := front w
  let l : Vec k 3 := back w
  let O := {t : Vec k 3 | t 0≠0}
  have aligned : quadricZeroCentreScalarPieceOn F (fun _ ↦ True) O ψ d v p l =
      scalarPiece ψ F {x | (back (m:=N) x) 0≠0} (largeTernaryZeroScalars fun x ↦ (back (m:=N) x) 0) h w := by
    dsimp only [quadricZeroCentreScalarPieceOn]
    rw [show Fin.append d p=h from Fin.append_castAdd_natAdd,show Fin.append v l=w from Fin.append_castAdd_natAdd]
    unfold scalarPiece
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq,largeTernaryZeroScalars,and_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul,O,p]
  rw [←aligned]
  change _ = if p 0=0 then 0 else _
  split_ifs with vanish
  · exact quadricZeroCentre_standard_noNormalShift F ψ d v p l vanish
  · rfl

theorem zeroCentre_rows_of_shiftSupport : ∃ (b : ℕ) (A : ℝ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)]
    (F : Poly k (6+3)), F.IsHomogeneous 3 → ∀ (M : Mat k 6), M.IsSymm →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) →
    quadricZeroCentreTangentEssential M B → zeroShiftSupport M B 4 (fun _ ↦ True) →
    2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
    ∀ (c : Vec k 3 → k),(∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B c x t) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → let y := fun x : Vec k (6+3) ↦ (back (m:=6) x) 0
    fitsFifth (n:=9) (fun z ↦ scalarPiece ψ F {x | y x≠0} (largeTernaryZeroScalars y) (front z) (back z)) A b := by
  classical
  obtain ⟨b,zero⟩ := zeroOutput_rows_of_shiftSupport
  obtain ⟨j,A,pos,nonzero⟩ := nonzeroOutput_rows
  refine ⟨b+j,11+A,by linarith,?_⟩
  intro k _ _ _ F cubic M sym B hb ess shift rank c model ψ nt y
  let O := {t : Vec k 3 | t 0≠0}
  let mask (x : Vec k (9+9)) (_ : k) := quadricZeroCentreEndpointMask O (back (m:=6) (front (m:=9) x))
  have zeroRows : fitsFifth (quadricZeroOutputScalarPiece F M B ψ) 11 b := by
    simpa only [ite_true] using zero k F cubic M sym B hb ess _ shift (by omega) c model ψ nt
  have joined := fitsFifth_add (by norm_num : (0:ℝ)≤11) pos
    zeroRows (nonzero k M sym B hb ess rank c ψ nt mask)
  apply (congrArg (fun G : Vec k (9+9) → ℂ ↦ fitsFifth G (11+A) (b+j)) ?_).mpr joined
  funext x
  let h : Vec k (6+3) := front x
  let w : Vec k (6+3) := back x
  let d : Vec k 6 := front h
  let v : Vec k 6 := front w
  let p : Vec k 3 := back h
  let l : Vec k 3 := back w
  let R (u : k) := v+u • quadricZeroCentreShift M B d p
  have sameL : back (m:=(6+3)+6) (n:=3) x=l :=
    funext fun i ↦ congrArg x (Fin.ext (Nat.add_assoc (6+3) 6 i))
  change scalarPiece ψ F {a | (back (m:=6) a) 0≠0} (largeTernaryZeroScalars fun a ↦ (back (m:=6) a) 0) h w=_
  rw [standardZeroCentre_eq]
  simp only [quadricZeroCentreNonzeroPart,sameL,mask]
  change (if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun _ ↦ True) O ψ d v p l)=
    (if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun u ↦ R u=0) O ψ d v p l)+
    (if p 0=0 then 0 else ∑ u∈Finset.univ.filter (fun u ↦ u≠0 ∧ R u≠0),
      quadricZeroCentreFixedUSum M B c d v p l ψ u (quadricZeroCentreEndpointMask O p))
  by_cases drop : p 0=0
  · simp [drop]
  simp only [ite_eq_right drop]
  rw [quadricZeroCentre_scalarPiece_reindexOn F M B c model,quadricZeroCentre_scalarPiece_reindexOn F M B c model]
  simp only [Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases nu : u=0 <;> by_cases hit : R u=0 <;> simp [nu,hit]

theorem zeroCentre_rows_of_rank : ∃ (b : ℕ) (A : ℝ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)]
    (F : Poly k (6+3)), F.IsHomogeneous 3 → ∀ (M : Mat k 6), M.IsSymm → 5≤M.rank →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) →
    quadricZeroCentreTangentEssential M B →
    2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
    ∀ (c : Vec k 3 → k),(∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B c x t) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → let y := fun x : Vec k (6+3) ↦ (back (m:=6) x) 0
    fitsFifth (n:=9) (fun z ↦ scalarPiece ψ F {x | y x≠0} (largeTernaryZeroScalars y) (front z) (back z)) A b := by
  obtain ⟨b,A,pos,rows⟩ := zeroCentre_rows_of_shiftSupport
  refine ⟨b,A,pos,?_⟩
  intro k _ _ _ F cubic M sym trans B hb ess rank c model ψ nt
  obtain ⟨H,cx,dim,hit⟩ := zeroShift_displacements_of_rank M B hb
  have support : zeroShiftSupport M B 4 (fun _ ↦ True) :=
    ⟨H,cx,dim.trans (by exact_mod_cast (show 9-M.rank≤4 by omega)),fun d p hp _ ↦ hit d p hp⟩
  exact rows k F cubic M sym B hb ess support rank c model ψ nt

theorem zeroCentre_rows : ∃ (b : ℕ) (A : ℝ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)]
    (F : Poly k (6+3)), F.IsHomogeneous 3 → ∀ (M : Mat k 6), M.IsSymm → M.det≠0 →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) →
    2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
    ∀ (c : Vec k 3 → k),(∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B c x t) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → let y := fun x : Vec k (6+3) ↦ (back (m:=6) x) 0
    fitsFifth (n:=9) (fun z ↦ scalarPiece ψ F {x | y x≠0} (largeTernaryZeroScalars y) (front z) (back z)) A b := by
  obtain ⟨b,A,pos,rows⟩ := zeroCentre_rows_of_rank
  refine ⟨b,A,pos,?_⟩
  intro k _ _ _ F cubic M sym det B hb rank c model ψ nt
  have unit := (Matrix.isUnit_iff_isUnit_det M).mpr det.isUnit
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr unit
  have rankM : M.rank=6 := by
    simpa using (mulVec_surjective_iff_rank_eq_card (M:=M)).mp (mulVec_surjective_iff_isUnit.mpr unit)
  have ess : quadricZeroCentreTangentEssential M B := fun x z _ ↦ inj (z.trans (Matrix.mulVec_zero M).symm)
  exact rows k F cubic M sym (by omega) B hb ess rank c model ψ nt

/-- The full zero-centre table for every positive binary output rank,
using a four-dimensional support for the free zero-shift family. -/
theorem zeroCentre_original_rows_of_shiftSupport (gauss : Claim.quadraticAndScalarSums) :
    ∃ (A : ℝ) (b : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],3<Fintype.card k →
      ∀ (F : Poly k 9), F.IsHomogeneous 3 → effective F=9 → ∀ M : Mat k 6,M.IsSymm →
      ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) →
      zeroShiftSupport M B 4 (fun _ ↦ True) →
      0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k),(∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦
        let h : Vec k 9 := front z
        let w : Vec k 9 := back z
        let p : Vec k 3 := back h
        if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun _ ↦ True) {t : Vec k 3 | t 0≠0}
          ψ (front (n:=3) h) (front (n:=3) w) p (back (m:=6) w)) A b := by
  classical
  obtain ⟨b₀,zero⟩ := zeroOutput_rows_of_shiftSupport
  obtain ⟨b₁,single⟩ := quadricZeroCentre_original_rankOne_nonzero_fitsFifth gauss 6 (by decide)
  obtain ⟨b₂,A,pos,multi⟩ := zeroCentre_rows_of_shiftSupport
  refine ⟨max 32 A,max (b₀+b₁) b₂,pos.trans (le_max_right ..),?_⟩
  intro k _ _ _ size F cubic full M sym B hb shift rank C model ψ nt
  have ess := quadricZeroCentre_tangentEssential_of_effective size F cubic full M sym B C model
  by_cases one : finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))=1
  · have first : fitsFifth (quadricZeroOutputScalarPiece F M B ψ) 11 b₀ := by
      simpa only [ite_true] using zero k F cubic M sym B hb ess _ shift rank C model ψ nt
    have second := single k size F cubic full M sym B hb one C model ψ nt
    exact ((quadricZeroCentre_assemble_outputs F M B C model ψ first second).enlarge (le_max_left ..)).monoConstant (le_max_left ..)
  · have rows := multi k F cubic M sym B hb ess shift (by omega) C model ψ nt
    dsimp only at rows
    simp_rw [standardZeroCentre_eq] at rows
    exact (rows.enlarge (le_max_right ..)).monoConstant (le_max_right ..)

theorem zeroCentre_original_rows_of_rank_at_least_four (gauss : Claim.quadraticAndScalarSums) :
    ∃ (A : ℝ) (b : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],3<Fintype.card k →
      ∀ (F : Poly k 9), F.IsHomogeneous 3 → effective F=9 → ∀ M : Mat k 6,M.IsSymm → 4≤M.rank →
      ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) →
      0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k),(∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦
        let h : Vec k 9 := front z
        let w : Vec k 9 := back z
        let p : Vec k 3 := back h
        if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun _ ↦ True) {t : Vec k 3 | t 0≠0}
          ψ (front (n:=3) h) (front (n:=3) w) p (back (m:=6) w)) A b := by
  obtain ⟨A,b,pos,rows⟩ := zeroCentre_original_rows_of_shiftSupport gauss
  refine ⟨A,b,pos,?_⟩
  intro k _ _ _ size F cubic full M sym trans B hb rank C model ψ nt
  have support : zeroShiftSupport M B 4 (fun _ ↦ True) := by
    by_cases high : 5≤M.rank
    · obtain ⟨H,cx,dim,hit⟩ := zeroShift_displacements_of_rank M B hb
      exact ⟨H,cx,dim.trans (by exact_mod_cast (show 9-M.rank≤4 by omega)),fun d p hp _ ↦ hit d p hp⟩
    · have ess := quadricZeroCentre_tangentEssential_of_effective size F cubic full M sym B C model
      obtain ⟨H,cx,dim,hit⟩ := zeroShift_displacements_of_singular_rank M sym (by omega) B hb ess
      exact ⟨H,cx,dim.trans (by exact_mod_cast (show 8-M.rank≤4 by omega)),fun d p hp _ ↦ hit d p hp⟩
  exact rows k size F cubic full M sym B hb support rank C model ψ nt

theorem zeroCentre_original_rows (gauss : Claim.quadraticAndScalarSums) :
    ∃ (A : ℝ) (b : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],3<Fintype.card k →
      ∀ (F : Poly k 9), F.IsHomogeneous 3 → effective F=9 → ∀ M : Mat k 6,M.IsSymm → 5≤M.rank →
      ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) →
      0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k),(∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦
        let h : Vec k 9 := front z
        let w : Vec k 9 := back z
        let p : Vec k 3 := back h
        if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun _ ↦ True) {t : Vec k 3 | t 0≠0}
          ψ (front (n:=3) h) (front (n:=3) w) p (back (m:=6) w)) A b := by
  obtain ⟨A,b,pos,rows⟩ := zeroCentre_original_rows_of_rank_at_least_four gauss
  exact ⟨A,b,pos,fun k _ _ _ size F cubic full M sym trans ↦ rows k size F cubic full M sym (by omega)⟩

end DimensionGrowth.NineRegular
