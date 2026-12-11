/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularZeroOutputSupport
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroPositiveOutput

/-! The complete zero-output part of the nonopposite zero centre in
width six. The two-scalar locus adds all six displacement equations. -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.NineRegular

theorem zeroOutput_ordinaryRows_of_shiftSupport (C : ℝ) (nonneg : 0 ≤ C) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)]
      (M : Mat k 6), M.IsSymm → ∀ (B : Fin 6 → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      ∀ (keep : Vec k 3 → Prop),zeroShiftSupport M B 5 keep →
      ∀ f : Vec k ((6+3)+(6+3)) → k → ℂ,
      (∀ x u, u∈quadricZeroOutputScalars M B x → ‖f x u‖ ≤ C*(residueSize k)^((6:ℝ)-1/2)) →
      fitsFifth (fun x ↦ if keep (back (m:=6) (front (m:=9) x)) then ∑ u ∈ quadricZeroOutputScalars M B x, f x u else 0) C b := by
  classical
  let n := 6+3
  let m := n+6
  obtain ⟨bS,joint⟩ := quadricZeroOutput_jointSupport 6 (by omega)
  obtain ⟨bT,second⟩ := zeroOutput_multipleSupport_of_shiftSupport
  let b := max ((m+3)+bS) ((m+3)+bT)
  refine ⟨(n+n)+b+3,?_⟩
  intro k _ _ _ M sym B hom keep support f each
  obtain ⟨S,cS,dS,hitS⟩ := joint k M B hom
  obtain ⟨T,cT,dT,hitT⟩ := second k M B keep support
  have sLift := quadricZeroCentre_threeFree S cS dS
  have tLift := quadricZeroCentre_threeFree T cT dT
  have coords (x : Vec k (n+n)) :
      Fin.append (Fin.append (front (m:=6) (front (m:=n) x)) (back (m:=6) (front (m:=n) x)))
        (front (m:=6) (back (m:=n) x)) = front (m:=m) (n:=3) x := by
    rw [show Fin.append (front (m:=6) (front (m:=n) x)) (back (m:=6) (front (m:=n) x)) =
      front (m:=n) x from Fin.append_castAdd_natAdd]
    exact @Fin.append_castAdd_natAdd (6+3) 6 k (front (m:=m) (n:=3) x)
  let V (x : Vec k (n+n)) := (quadricZeroOutputScalars M B x).filter (fun _ ↦ keep (back (m:=6) (front (m:=9) x)))
  have sum (x : Vec k (n+n)) : (∑ u ∈ V x, f x u)=
      if keep (back (m:=6) (front (m:=9) x)) then ∑ u ∈ quadricZeroOutputScalars M B x, f x u else 0 := by
    by_cases on : keep (back (m:=6) (front (m:=9) x)) <;> simp [V,on]
  simp_rw [←sum]
  apply fitsFifth_scalarFamily (11/2:ℝ) C 5 10 nonneg (by decide) (by decide)
    (by norm_num [n]) (by norm_num [n]) (by norm_num [n])
    _ _ V f (sLift.1.enlarge (le_max_left ..)) sLift.2 (tLift.1.enlarge (le_max_right ..)) tLift.2
  · intro x u hu
    have bound := each x u (Finset.mem_filter.mp hu).1
    norm_num at bound ⊢
    exact bound
  · intro x u hu
    change geomGrid S (front (m:=m) (n:=3) x)
    rw [←coords]
    exact hitS _ _ _ u ((quadricZeroOutput_mem_scalars ..).mp (Finset.mem_filter.mp hu).1).2.2
  · intro x u v ne hu hv
    change geomGrid T (front (m:=m) (n:=3) x)
    rw [←coords]
    obtain ⟨hu,hk⟩ := Finset.mem_filter.mp hu
    obtain ⟨hp,_,cu⟩ := (quadricZeroOutput_mem_scalars ..).mp hu
    exact hitT _ _ _ hp hk u v ne cu ((quadricZeroOutput_mem_scalars ..).mp (Finset.mem_filter.mp hv).1).2.2

theorem zeroOutput_ordinaryRows (C : ℝ) (nonneg : 0 ≤ C) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)]
      (M : Mat k 6), M.IsSymm → ∀ (B : Fin 6 → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      4≤M.rank → ∀ f : Vec k ((6+3)+(6+3)) → k → ℂ,
      (∀ x u, u∈quadricZeroOutputScalars M B x → ‖f x u‖ ≤ C*(residueSize k)^((6:ℝ)-1/2)) →
      fitsFifth (fun x ↦ ∑ u ∈ quadricZeroOutputScalars M B x, f x u) C b := by
  obtain ⟨b,rows⟩ := zeroOutput_ordinaryRows_of_shiftSupport C nonneg
  refine ⟨b,?_⟩
  intro k _ _ _ M sym B bh rank f each
  obtain ⟨H,cx,dim,hit⟩ := zeroShift_displacements_of_rank M B bh
  have support : zeroShiftSupport M B 5 (fun _ ↦ True) :=
    ⟨H,cx,dim.trans (by exact_mod_cast (show 9-M.rank≤5 by omega)),fun d p hp _ ↦ hit d p hp⟩
  simpa only [ite_true] using rows k M sym B bh _ support f each

theorem zeroRay_topRows_of_shiftSupport :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (F : Poly k (6+3)), F.IsHomogeneous 3 →
      ∀ (M : Mat k 6), M.IsSymm → ∀ (B : Fin 6 → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      quadricZeroCentreTangentEssential M B → ∀ (keep : Vec k 3 → Prop),zeroShiftSupport M B 4 keep → ∀ (g : Vec k 2), g≠0 →
      (∀ i, eval g (quadricZeroCentreRestriction B i)=0) → ∀ (ψ : AddChar k ℂ),
      fitsFifth (fun x ↦ if keep (back (m:=6) (front (m:=9) x)) then quadricZeroRayTopSum F M B ψ g x else 0) 1 b := by
  classical
  let n := 6+3
  obtain ⟨b,tops⟩ := quadricZeroLine_top_supports 6
  obtain ⟨c,more⟩ := zeroLine_multipleTopSupport_of_shiftSupport
  refine ⟨(n+n)+max b c+3,?_⟩
  intro k _ _ _ F cubic M sym B hom ess keep support g ng root ψ
  obtain ⟨S,_,cS,dS,_,_,hit⟩ := tops k F cubic M sym B hom ess g ng root
  obtain ⟨T,cT,dT,second⟩ := more k F M B keep support g ng
  let Y (x : Vec k (n+n)) := ((quadricZeroOutputScalars M B x).filter (quadricZeroRayTop F g (front x) (back x))).filter
    (fun _ ↦ keep (back (m:=6) (front (m:=9) x)))
  let main (x : Vec k (n+n)) (u : k) := (Fintype.card k:ℂ)^6*ψ (u*eval (front (m:=n) x) F)
  have sum (x : Vec k (n+n)) : (∑ u ∈ Y x, main x u)=
      if keep (back (m:=6) (front (m:=9) x)) then quadricZeroRayTopSum F M B ψ g x else 0 := by
    by_cases on : keep (back (m:=6) (front (m:=9) x)) <;> simp [Y,on,main,quadricZeroRayTopSum]
  have mem {x : Vec k (n+n)} {u : k} (hu : u∈Y x) :
      (back (m:=6) (front (m:=n) x)) 0≠0 ∧ quadricZeroLineZeroOutput M B (front x) (back x) u ∧
        quadricZeroLineTopTwists F g (front x) (back x) u := by
    obtain ⟨v,t⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
    obtain ⟨hp,_,c⟩ := (quadricZeroOutput_mem_scalars ..).mp v
    exact ⟨hp,c,t.2⟩
  simp_rw [←sum]
  apply fitsFifth_scalarFamily (6:ℝ) 1 7 13 (by norm_num) (by decide) (by decide)
    (by norm_num [n]) (by norm_num [n]) (by norm_num [n])
    S T Y main (cS.enlarge (le_max_left ..)) dS (cT.enlarge (le_max_right ..)) dT
  · intro x u _; simp [main,residueSize]
  · intro x u hu; exact (hit x (mem hu).1).1 u (mem hu).2
  · intro x u v ne hu hv; exact second x (mem hu).1 (Finset.mem_filter.mp hu).2 u v ne (mem hu).2 (mem hv).2

theorem zeroRay_topRows :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (F : Poly k (6+3)), F.IsHomogeneous 3 →
      ∀ (M : Mat k 6), M.IsSymm → ∀ (B : Fin 6 → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      5≤M.rank → quadricZeroCentreTangentEssential M B → ∀ (g : Vec k 2), g≠0 →
      (∀ i, eval g (quadricZeroCentreRestriction B i)=0) → ∀ (ψ : AddChar k ℂ),
      fitsFifth (quadricZeroRayTopSum F M B ψ g) 1 b := by
  obtain ⟨b,rows⟩ := zeroRay_topRows_of_shiftSupport
  refine ⟨b,?_⟩
  intro k _ _ _ F cubic M sym B bh rank ess g ng root ψ
  obtain ⟨H,cx,dim,hit⟩ := zeroShift_displacements_of_rank M B bh
  have support : zeroShiftSupport M B 4 (fun _ ↦ True) :=
    ⟨H,cx,dim.trans (by exact_mod_cast (show 9-M.rank≤4 by omega)),fun d p hp _ ↦ hit d p hp⟩
  simpa only [ite_true] using rows k F cubic M sym B bh ess _ support g ng root ψ

/-- All common binary directions, their cubic or linear residual phases,
and the origin are included on the original two open endpoints. -/
theorem zeroOutput_rows_of_shiftSupport : ∃ b,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)]
    (F : Poly k (6+3)),F.IsHomogeneous 3 → ∀ M : Mat k 6,M.IsSymm →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
    ∀ (keep : Vec k 3 → Prop),zeroShiftSupport M B 4 keep →
    0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
    ∀ C : Vec k 3 → k,(∀ x p,eval (Fin.append x p) F=quadricZeroCentreModel M B C x p) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z ↦ if keep (back (m:=6) (front (m:=9) z))
      then quadricZeroOutputScalarPiece F M B ψ z else 0) 11 b := by
  obtain ⟨d,ordinary⟩ := zeroOutput_ordinaryRows_of_shiftSupport 9 (by norm_num)
  obtain ⟨b,top⟩ := zeroRay_topRows_of_shiftSupport
  refine ⟨d+2*b,?_⟩
  intro k _ _ _ F cubic M sym B hb ess keep support rank C model ψ nt
  exact quadricZeroOutput_of_scalarRows_on F cubic M sym B hb rank C model ψ nt
    (fun z ↦ keep (back (m:=6) (front (m:=9) z))) (ordinary k M sym B hb keep (support.mono (by decide)))
    (fun g ng root ↦ top k F cubic M sym B hb ess keep support g ng root ψ)

theorem zeroOutput_rows_of_rank : ∃ b,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)]
    (F : Poly k (6+3)),F.IsHomogeneous 3 → ∀ M : Mat k 6,M.IsSymm → 5≤M.rank →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
    0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
    ∀ C : Vec k 3 → k,(∀ x p,eval (Fin.append x p) F=quadricZeroCentreModel M B C x p) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (quadricZeroOutputScalarPiece F M B ψ) 11 b := by
  obtain ⟨b,rows⟩ := zeroOutput_rows_of_shiftSupport
  refine ⟨b,?_⟩
  intro k _ _ _ F cubic M sym trans B hb ess rank C model ψ nt
  obtain ⟨H,cx,dim,hit⟩ := zeroShift_displacements_of_rank M B hb
  have support : zeroShiftSupport M B 4 (fun _ ↦ True) :=
    ⟨H,cx,dim.trans (by exact_mod_cast (show 9-M.rank≤4 by omega)),fun d p hp _ ↦ hit d p hp⟩
  simpa only [ite_true] using rows k F cubic M sym B hb ess _ support rank C model ψ nt

theorem zeroOutput_rows : ∃ b,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)]
    (F : Poly k (6+3)),F.IsHomogeneous 3 → ∀ M : Mat k 6,M.IsSymm → M.det≠0 →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) →
    0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
    ∀ C : Vec k 3 → k,(∀ x p,eval (Fin.append x p) F=quadricZeroCentreModel M B C x p) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (quadricZeroOutputScalarPiece F M B ψ) 11 b := by
  obtain ⟨b,rows⟩ := zeroOutput_rows_of_rank
  refine ⟨b,?_⟩
  intro k _ _ _ F cubic M sym det B hb rank C model ψ nt
  have unit := (Matrix.isUnit_iff_isUnit_det M).mpr det.isUnit
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr unit
  have rankM : M.rank=6 := by
    simpa using (mulVec_surjective_iff_rank_eq_card (M:=M)).mp (mulVec_surjective_iff_isUnit.mpr unit)
  have ess : quadricZeroCentreTangentEssential M B := fun x z _ ↦ inj (z.trans (Matrix.mulVec_zero M).symm)
  exact rows k F cubic M sym (by omega) B hb ess rank C model ψ nt

end DimensionGrowth.NineRegular
