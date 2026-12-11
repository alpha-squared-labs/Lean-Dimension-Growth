/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularZeroShift
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineTopSupport
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! The two multiple-scalar loci at zero binary output in the nine-variable fourth-moment argument,
before and after both normal-frequency slopes are tested. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem zeroOutput_multipleSupport_of_shiftSupport : ∃ b,∀ (k : Type) [Field k] [NeZero (2:k)]
    (M : Mat k 6) (B : Fin 6 → Poly k 3) (keep : Vec k 3 → Prop),zeroShiftSupport M B 5 keep →
    ∃ T : Set (Vec (Alg k) ((6+3)+6)),complexity T b ∧ codimAtLeast T 10 ∧
      ∀ (d v : Vec k 6) (p : Vec k 3),p 0≠0 → keep p → ∀ u t : k,u≠t →
        v+u • quadricZeroCentreShift M B d p=0 → v+t • quadricZeroCentreShift M B d p=0 →
          geomGrid T (Fin.append (Fin.append d p) v) := by
  obtain ⟨b,images⟩ := parametrizedImage_complexity 9 0 (9+6) 19 1
  refine ⟨b,?_⟩
  intro k _ _ M B keep support
  obtain ⟨H,cx,dim,mem⟩ := support
  let K := Alg k
  let η := algebraMap k K
  let P : Fin (9+6) → Poly K (9+0) := Fin.append (fun i ↦ X (i.castAdd 0)) (fun _ ↦ 0)
  have size := images K H P cx (fun i ↦ by cases i using Fin.addCases <;> simp [P,-Fin.natAdd_eq_addNat])
  refine ⟨_,size,Or.inr ⟨by decide,?_⟩,?_⟩
  · have bound := parametrizedImage_dimension H P
    rw [Nat.cast_zero,add_zero] at bound
    exact bound.trans dim
  intro d v p hp hk u t ne cu ct
  obtain ⟨hv,hD⟩ := quadricZeroCentre_twoScalars_in_output (⊥ : Submodule k (Vec k 6)) v
    (quadricZeroCentreShift M B d p) ne cu ct
  have origin : v=0 := hv
  let h := Fin.append d p
  refine ⟨extendVec η h,mem d p hp hk hD,Fin.elim0,funext fun i ↦ ?_⟩
  cases i using Fin.addCases with
  | left i =>
    change eval _ (P (i.castAdd 6))=η (Fin.append h v (i.castAdd 6))
    simp only [P,Fin.append_left,eval_X];rfl
  | right i =>
    change eval _ (P (i.natAdd 9))=η (Fin.append h v (i.natAdd 9))
    simp [P,origin,-Fin.natAdd_eq_addNat]

theorem zeroOutput_multipleSupport : ∃ b,∀ (k : Type) [Field k] [NeZero (2:k)]
    (M : Mat k 6),4≤M.rank → ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) →
    ∃ T : Set (Vec (Alg k) ((6+3)+6)),complexity T b ∧ codimAtLeast T 10 ∧
      ∀ (d v : Vec k 6) (p : Vec k 3),p 0≠0 → ∀ u t : k,u≠t →
        v+u • quadricZeroCentreShift M B d p=0 → v+t • quadricZeroCentreShift M B d p=0 →
          geomGrid T (Fin.append (Fin.append d p) v) := by
  obtain ⟨b,rows⟩ := zeroOutput_multipleSupport_of_shiftSupport
  refine ⟨b,?_⟩
  intro k _ _ M rank B hb
  obtain ⟨H,cx,dim,hit⟩ := zeroShift_displacements_of_rank M B hb
  have support : zeroShiftSupport M B 5 (fun _ ↦ True) :=
    ⟨H,cx,dim.trans (by exact_mod_cast (show 9-M.rank≤5 by omega)),fun d p hp _ ↦ hit d p hp⟩
  simpa only [true_implies] using rows k M B _ support

/-- Two distinct full scalar slopes at a common nonzero binary root force
all six tangential frequency equations and both tested normal frequencies. -/
theorem zeroLine_multipleTopSupport_of_shiftSupport : ∃ b,∀ (k : Type) [Field k] [NeZero (2:k)]
    (F : Poly k (6+3)) (M : Mat k 6) (B : Fin 6 → Poly k 3) (keep : Vec k 3 → Prop),zeroShiftSupport M B 4 keep →
    ∀ (g : Vec k 2),g≠0 → ∃ T : Set (Vec (Alg k) (9+9)),complexity T b ∧ codimAtLeast T 13 ∧
    ∀ (x : Vec k (9+9)),let h : Vec k (6+3) := front (n:=9) x; let w : Vec k (6+3) := back (m:=9) x
      let top (u : k) := quadricZeroLineZeroOutput M B h w u ∧ quadricZeroLineTopTwists F g h w u
      (back (m:=6) (n:=3) h) 0≠0 → keep (back (m:=6) (n:=3) h) → ∀ u v,u≠v → top u → top v → geomGrid T x := by
  obtain ⟨b,charts⟩ := quadricZeroLine_topSet_complexity 6 19
  refine ⟨b,?_⟩
  intro k _ _ F M B keep support g ng
  let η := algebraMap k (Alg k)
  let g' := extendVec η g
  have ng' : g'≠0 := fun eq ↦ ng (funext fun i ↦ (map_eq_zero η).mp (congrFun eq i))
  obtain ⟨H,cH,dH,memH⟩ := support
  let T := quadricZeroLineTopSet H g' (fun _ ↦ 0) 0 0
  have cx : complexity T b := charts (Alg k) H g' _ _ _ cH (by simp) (by simp) (by simp)
  have dim := quadricZeroLine_topSet_zero_dimension H g' ng' dH ⟨_,cx⟩
  refine ⟨T,cx,Or.inr ⟨by decide,dim⟩,?_⟩
  intro x h w top hp hk u v ne hu hv
  let D := quadricZeroCentreShiftPolynomials M B
  let A := quadricZeroLineMixedPolynomial F (quadricZeroLineDirection 6 g)
  let E : Vec k 6 × (k × k) := ((fun i ↦ eval h (D i)),eval h A,2*eval h F)
  have freq (s : k) (hs : top s) : quadricZeroLineFrequency g h w=(-s) • E :=
    quadricZeroLine_top_conditions F M B g h w s hs.1 hs.2
  have dif : ((-u)-(-v)) • E=0 := by rw [sub_smul,←freq u hu,←freq v hv,sub_self]
  have zero := (smul_eq_zero.mp dif).resolve_left (sub_ne_zero.mpr (fun eq ↦ ne (neg_inj.mp eq)))
  have noFreq : quadricZeroLineFrequency g h w=0 := by rw [freq u hu,zero,smul_zero]
  have d0 : quadricZeroCentreShift M B (front h) (back h)=0 := by
    funext i
    have ev := quadricZeroCentre_shiftPolynomials_eval M B (front h) (back h) i
    rw [show Fin.append (front (m:=6) h) (back (m:=6) h)=h from Fin.append_castAdd_natAdd] at ev
    exact ev.symm.trans (congrFun (congrArg Prod.fst zero) i)
  have sh := memH (front h) (back h) hp hk d0
  rw [show Fin.append (front (m:=6) h) (back (m:=6) h)=h from Fin.append_castAdd_natAdd] at sh
  have hit := quadricZeroLine_topSet_grid H g (fun _ ↦ 0) 0 0 x 0 sh hp (by rw [zero_smul];exact noFreq)
  simpa [T,g',geometric] using hit

theorem zeroLine_multipleTopSupport : ∃ b,∀ (k : Type) [Field k] [NeZero (2:k)]
    (F : Poly k (6+3)) (M : Mat k 6),5≤M.rank → ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) →
    ∀ (g : Vec k 2),g≠0 → ∃ T : Set (Vec (Alg k) (9+9)),complexity T b ∧ codimAtLeast T 13 ∧
    ∀ (x : Vec k (9+9)),let h : Vec k (6+3) := front (n:=9) x; let w : Vec k (6+3) := back (m:=9) x
      let top (u : k) := quadricZeroLineZeroOutput M B h w u ∧ quadricZeroLineTopTwists F g h w u
      (back (m:=6) (n:=3) h) 0≠0 → ∀ u v,u≠v → top u → top v → geomGrid T x := by
  obtain ⟨b,rows⟩ := zeroLine_multipleTopSupport_of_shiftSupport
  refine ⟨b,?_⟩
  intro k _ _ F M rank B hb
  obtain ⟨H,cx,dim,hit⟩ := zeroShift_displacements_of_rank M B hb
  have support : zeroShiftSupport M B 4 (fun _ ↦ True) :=
    ⟨H,cx,dim.trans (by exact_mod_cast (show 9-M.rank≤4 by omega)),fun d p hp _ ↦ hit d p hp⟩
  simpa only [true_implies] using rows k F M B _ support

end DimensionGrowth.NineRegular
