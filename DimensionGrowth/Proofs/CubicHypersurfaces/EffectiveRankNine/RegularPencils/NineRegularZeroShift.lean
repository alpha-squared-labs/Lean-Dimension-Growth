/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroOutputSupport
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalGroundPencil

/-! At zero centre with nonzero normal displacement, the vanishing of
the tangential shift fixes the displacement modulo the quadratic radical. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A displacement support for the retained zeros of the tangential shift. -/
@[expose] def zeroShiftSupport {k : Type} [Field k] (M : Mat k 6) (B : Fin 6 → Poly k 3)
    (e : ℕ) (keep : Vec k 3 → Prop) : Prop :=
  ∃ H : Set (Vec (Alg k) 9),complexity H 19 ∧ affineDim H≤↑e ∧
    ∀ d p,p 0≠0 → keep p → quadricZeroCentreShift M B d p=0 → geomGrid H (Fin.append d p)

theorem zeroShiftSupport.mono {k : Type} [Field k] {M : Mat k 6} {B : Fin 6 → Poly k 3}
    {e f : ℕ} {keep : Vec k 3 → Prop} (h : zeroShiftSupport M B e keep) (le : e≤f) :
    zeroShiftSupport M B f keep := by
  obtain ⟨H,cx,dim,hit⟩ := h
  exact ⟨H,cx,dim.trans (by exact_mod_cast le),hit⟩

/-- Over each allowable normal displacement the tangential fibre is a
coset of the radical. The chart consists of the six original equations. -/
theorem zeroShift_displacements_over_normalLocus {k : Type} [Field k] [NeZero (2:k)] (M : Mat k 6)
    (B : Fin 6 → Poly k 3) (hb : ∀ i,(B i).IsHomogeneous 2) {e : ℕ}
    (Z : Set (Vec (Alg k) 3)) (dimZ : dimAtMost Z e)
    (base : ∀ (d : Vec (Alg k) 6) (p : Vec (Alg k) 3),p 0≠0 →
      quadricZeroCentreShift (M.map (algebraMap k (Alg k))) (fun i ↦ geometric (B i)) d p=0 → p∈Z) :
    ∃ H : Set (Vec (Alg k) (6+3)),complexity H 19 ∧ affineDim H≤↑(e+(6-M.rank)) ∧
      ∀ d p,p 0≠0 → quadricZeroCentreShift M B d p=0 → geomGrid H (Fin.append d p) := by
  let K := Alg k
  let η := algebraMap k K
  let A := M.map η
  let G := fun i ↦ geometric (B i)
  let D := quadricZeroCentreShiftPolynomials A G
  let Y : Poly K (6+3) := X ((0:Fin 3).natAdd 6)
  let H : Chart K (6+3) := ⟨List.ofFn D,[Y]⟩
  have size : H.bounded 9 := by
    refine ⟨by simp [H],?_⟩
    intro P hp
    rcases List.mem_append.mp hp with hd|hy
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
      exact (quadricZeroCentre_shiftPolynomials_homogeneous A G (fun j ↦ (hb j).map η) i).totalDegree_le.trans (by decide)
    · have eq : P=Y := by simpa [H] using hy
      simp [eq,Y]
  have cx : complexity H.carrier 19 := Chart.complexity_carrier size
  have charact (h : Vec K (6+3)) : h∈H.carrier ↔
      quadricZeroCentreShift A G (front h) (back h)=0 ∧ (back (m:=6) h) 0≠0 := by
    have ev (i) := quadricZeroCentre_shiftPolynomials_eval A G (front (n:=3) h) (back (m:=6) h) i
    rw [show Fin.append (front (n:=3) h) (back (m:=6) h)=h from Fin.append_castAdd_natAdd] at ev
    simp only [H,Chart.carrier,Set.mem_ofPred_eq,List.mem_ofFn,List.mem_singleton,forall_exists_index,
      forall_apply_eq_imp_iff,Y]
    constructor
    · rintro ⟨eq,unit⟩
      exact ⟨funext fun i ↦ (ev i).symm.trans (eq i),by simpa only [eval_X,back] using unit _ rfl⟩
    · rintro ⟨eq,unit⟩
      refine ⟨fun i ↦ (ev i).trans (congrFun eq i),?_⟩
      rintro _ rfl
      simpa only [eval_X,back] using unit
  have rk : M.rank+finrank K A.mulVecLin.ker=6 := by
    simpa only [finrank_range_mulVecLin,A,RegularRadical.matrixRank_map,finrank_fin_fun]
      using A.mulVecLin.finrank_range_add_finrank_ker
  have ne : (2:K)≠0 := by simpa only [map_ofNat] using (map_ne_zero η).mpr (NeZero.ne (2:k))
  have slices (p : Vec K 3) :
      dimAtMost {d | Fin.append d p∈H.carrier} (finrank K A.mulVecLin.ker) := by
    let c := 2*p 0
    let value := c⁻¹ • (-quadricZeroCentreOutputs G p)
    apply dimAtMost_subset _ (affineLinearFibre_dimension A.mulVecLin value)
    intro d hd
    have ⟨zero,hp⟩ := (charact (Fin.append d p)).mp hd
    rw [show front (Fin.append d p)=d from funext (Fin.append_left d p)] at zero
    rw [show back (Fin.append d p)=p from funext (Fin.append_right d p)] at zero hp
    have eq : c • A.mulVec d = -quadricZeroCentreOutputs G p := eq_neg_of_add_eq_zero_left zero
    change A.mulVec d = c⁻¹ • (-quadricZeroCentreOutputs G p)
    rw [←eq,inv_smul_smul₀ (mul_ne_zero ne hp)]
  have dim := affineDim_le_of_dimAtMost (incidence_dimension_over_tail H.carrier ⟨_,cx⟩ Z dimZ
    (fun h hh ↦ base (front h) (back h) ((charact h).mp hh).2 ((charact h).mp hh).1) slices)
  rw [show finrank K A.mulVecLin.ker=6-M.rank by omega] at dim
  refine ⟨H.carrier,cx,dim,?_⟩
  intro d p hp z
  let h := Fin.append d p
  let d' := extendVec η d
  let p' := extendVec η p
  have read : extendVec η h=Fin.append d' p' := by
    funext i;cases i using Fin.addCases <;> simp [extendVec,h,d',p',-Fin.natAdd_eq_addNat]
  change extendVec η h∈H.carrier
  rw [read,charact,show front (Fin.append d' p')=d' from funext (Fin.append_left d' p'),
    show back (Fin.append d' p')=p' from funext (Fin.append_right d' p')]
  refine ⟨funext fun i ↦ ?_,(map_ne_zero η).mpr hp⟩
  have ev : eval p' (G i)=η (eval p (B i)) := (eval_map ..).trans (eval₂_comp η p _).symm
  change 2*η (p 0)*(A.mulVec d') i+eval p' (G i)=0
  have hz := congrArg η (congrFun z i)
  change η (2*p 0*(M.mulVec d) i+eval p (B i))=η 0 at hz
  have mv : (A.mulVec d') i=η ((M.mulVec d) i) := (η.map_mulVec M d i).symm
  rw [ev,mv]
  simpa only [map_zero,map_add,map_mul,map_ofNat] using hz

/-- With no restriction on the normal displacement only three normal
coordinates and the quadratic radical contribute to the dimension. -/
theorem zeroShift_displacements_of_rank {k : Type} [Field k] [NeZero (2:k)] (M : Mat k 6)
    (B : Fin 6 → Poly k 3) (hb : ∀ i,(B i).IsHomogeneous 2) :
    ∃ H : Set (Vec (Alg k) (6+3)),complexity H 19 ∧ affineDim H≤↑(9-M.rank) ∧
      ∀ d p,p 0≠0 → quadricZeroCentreShift M B d p=0 → geomGrid H (Fin.append d p) := by
  have rank : M.rank≤6 := M.rank_le_width.trans_eq (Fintype.card_fin 6)
  have size : 3+(6-M.rank)=9-M.rank := by omega
  simpa only [size] using zeroShift_displacements_over_normalLocus M B hb (e:=3) Set.univ
    (dimAtMost_of_affineDim_le _ (affineDim_univ 3).le) (fun _ _ _ _ ↦ Set.mem_univ _)

theorem zeroShift_displacements {k : Type} [Field k] [NeZero (2:k)] (M : Mat k 6) (det : M.det≠0)
    (B : Fin 6 → Poly k 3) (hb : ∀ i,(B i).IsHomogeneous 2) :
    ∃ H : Set (Vec (Alg k) (6+3)),complexity H 19 ∧ affineDim H≤3 ∧
      ∀ d p,p 0≠0 → quadricZeroCentreShift M B d p=0 → geomGrid H (Fin.append d p) := by
  have rank : M.rank=6 := by
    simpa using (mulVec_surjective_iff_rank_eq_card (M:=M)).mp
      (mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr det.isUnit))
  simpa [rank] using zeroShift_displacements_of_rank M B hb

end DimensionGrowth.NineRegular
