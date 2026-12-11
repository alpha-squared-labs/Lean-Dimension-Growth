/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalKernelLocus
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalOppositeGeometry
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalOppositeGeometry
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalHessian
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeRows
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient

/-! Original Hessian displacement costs in the count for pencils with moving radicals, with the
moving generic kernel and every exceptional direction included. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.MovingRadical
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)] {n N r : ℕ}

/-- An original Hessian of rank at most two has zero normal displacement
and tangent displacement in the union of the binary kernels. -/
theorem lowHessianCodim {F : Poly k n} (hom : F.IsHomogeneous 3) (P : Pencil k N)
    (model : P.hasModel F) (floor : P.minRank 3) (four : 4≤r)
    (peak : ∃ t : Vec k 2,(P.matrix t).rank=r) :
    codimAtLeast {h | (hessian F h).rank≤2} 5 := by
  obtain ⟨R,sur,val⟩ := model
  let e := splitEndpointCoordinates k N 2
  let L := e.symm.toLinearMap.comp R
  let X := e.symm.toLinearMap.comp (LinearMap.inl k (Vec k N) (Vec k 2))
  let J := (LinearMap.fst k (Vec k N) (Vec k 2)).comp e.toLinearMap
  let S := {x : Vec k N | ∃ t : Vec k 2,t≠0 ∧ (P.matrix t) *ᵥ x=0}
  have back (x) : J (X x)=x := congrArg Prod.fst (e.apply_symm_apply (x,0))
  have dim := linearImage_dimension_le S (X '' S) J X
    (by rintro _ ⟨x,hx,rfl⟩;rwa [back]) (by rintro _ ⟨x,_,rfl⟩;rw [back])
  have bound := (affineDim_le_of_dimAtMost (kernelLocus_dimension P floor four peak))
  obtain ⟨p,rp⟩ := peak
  have cap : r≤N := by simpa only [←rp,Fintype.card_fin] using (P.matrix p).rank_le_card_height
  have cod : codimAtLeast (X '' S) 5 := Or.inr ⟨by omega,by
    rw [show N+2-5=N-3 by omega]
    exact dim.trans bound⟩
  apply MovingEightOpposite.restrict_cost (T:=L ⁻¹' (X '' S)) _ (codimAtLeast_surjectivePreimage L (e.symm.surjective.comp sur) cod)
  intro h hh
  obtain ⟨tang,q,nq,killed⟩ := (P.displacementHessianBlocks hom R sur val floor h).2.1 hh
  exact ⟨(R h).1,⟨q,nq,killed⟩,congrArg e.symm (Prod.ext rfl tang.symm)⟩

/-- The geometric Hessian has rank at least five on a nonempty open
of the effective cubic. -/
theorem middleHessianCodim {F : Poly k (N+2)} (hom : F.IsHomogeneous 3)
    (eff : effective F=N+2) (P : Pencil k N) (model : P.hasModel F)
    (four : 4≤r) (active : r=4 → 0<finrank k P.commonRadical)
    (peak : ∃ t : Vec k 2,(P.matrix t).rank=r) :
    codimAtLeast {h | (hessian F h).rank≤4} 1 := by
  obtain ⟨R,onto,values⟩ := model
  obtain ⟨J,right⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (v) : R (J v)=v := LinearMap.congr_fun right v
  let L := J.comp (LinearMap.inl k (Vec k N) (Vec k 2))
  have lift (w) : R (L w)=(w,0) := split _
  have inj : Function.Injective L := fun a b eq ↦ congrArg Prod.fst ((lift a).symm.trans ((congrArg R eq).trans (lift b)))
  let A := P.commonRadical.map L
  have dim : finrank k A=finrank k P.commonRadical := (Submodule.equivMapOfInjective L inj _).finrank_eq.symm
  let Q := (LinearMap.snd k (Vec k N) (Vec k 2)).comp R
  obtain ⟨t,atRank⟩ := peak
  have high : ∃ z : Vec k (N+2),5≤(hessian F z).rank := by
    by_cases five : 5≤r
    · let z := J (0,t)
      have hit : (R z).2=t := congrArg Prod.snd (split _)
      have block := RegularRadical.member_bound P hom R values L lift z
      rw [hit,atRank] at block
      exact ⟨z,by omega⟩
    have nonzero : 0<finrank k P.commonRadical := active (by omega)
    obtain ⟨W,nw,openRank⟩ := pencilRank_principalOpen P Q (fun s ↦ ⟨J (0,s),congrArg Prod.snd (split _)⟩) t
    obtain ⟨z,good,images⟩ := RegularRadical.oneRadicalHessian_onOpen hom eff A (by omega) nw
    have inside : A≤(P.matrix (R z).2).mulVecLin.ker.map L := Submodule.map_mono (iInf_le _ _)
    have gain := (Nat.add_le_add (openRank z good) (Nat.mul_le_mul_left 2
      (images.trans (Submodule.finrank_mono (Submodule.map_mono inside))))).trans (RegularRadical.member_bound P hom R values L lift z)
    exact ⟨z,by omega⟩
  obtain ⟨z,high⟩ := high
  let H : Mat (Poly k (N+2)) (N+2) := Matrix.of fun i j ↦ pderiv i (pderiv j F)
  have evalH (v : Vec k (N+2)) : H.map (eval v)=hessian F v := rfl
  have small := fiveTernary_rankDrop_dimension (d:=N+1) H z (r:=5) (evalH z ▸ high)
  refine Or.inr ⟨by omega,?_⟩
  have fits : dimAtMost {v | (hessian F v).rank≤4} ((N+1:ℕ):ℤ) := by simpa only [evalH,Nat.lt_succ_iff] using small
  exact affineDim_le_of_dimAtMost fits

/-- All parity-dependent opposite-scalar costs on the nonvertex part
of the full-effective cubic. -/
theorem oppositeRankStrata {F : Poly k (N+2)} (hom : F.IsHomogeneous 3)
    (eff : effective F=N+2) (P : Pencil k N) (model : P.hasModel F) (floor : P.minRank 3)
    (four : 4≤r) (active : r=4 → 0<finrank k P.commonRadical)
    (peak : ∃ t : Vec k 2,(P.matrix t).rank=r) (j : ℕ) :
    codimAtLeast {h | h≠0 ∧ (hessian F h).rank=j} (if Even j then 9-2*j else 7-2*j) := by
  by_cases zero : j=0
  · subst j
    left
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro h ⟨nz,rk⟩
    apply nz
    have bot : (cubicHessianMap F).ker=⊥ := by
      rw [cubicHessianMap_ker hom]
      apply Submodule.finrank_eq_zero.mp
      have dim := (vertex_kernel_rank F).2
      rw [eff] at dim
      exact Nat.add_left_cancel (dim.trans (Nat.add_zero _).symm)
    apply LinearMap.ker_eq_bot.mp bot
    let A := hessian F h
    have nullity : finrank k A.mulVecLin.range=0 := (finrank_range_mulVecLin A).trans rk
    have gone : A.mulVecLin=0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp nullity)
    rw [cubicHessianMap_apply hom,map_zero]
    ext i j
    change A i j=0
    simpa only [LinearMap.zero_apply,Pi.zero_apply,Matrix.mulVecLin_apply,mulVec_single_one,Matrix.col_apply] using
      congrFun (LinearMap.congr_fun gone (Pi.single j 1)) i
  by_cases low : j≤2
  · have cost : (if Even j then 9-2*j else 7-2*j)=5 := by
      have : j=1 ∨ j=2 := by omega
      rcases this with rfl|rfl <;> decide
    rw [cost]
    exact MovingEightOpposite.restrict_cost (fun h hh ↦ hh.2.le.trans low)
      (lowHessianCodim hom P model floor four peak)
  by_cases mid : j≤4
  · have cost : (if Even j then 9-2*j else 7-2*j)=1 := by
      have : j=3 ∨ j=4 := by omega
      rcases this with rfl|rfl <;> decide
    rw [cost]
    exact MovingEightOpposite.restrict_cost (fun h hh ↦ hh.2.le.trans mid)
      (middleHessianCodim hom eff P model four active peak)
  have cost : (if Even j then 9-2*j else 7-2*j)=0 := by split <;> omega
  rw [cost]
  exact Or.inr ⟨Nat.zero_le _,(affineDim_mono (Set.subset_univ _)).trans_eq (by simp [affineDim_univ])⟩

end DimensionGrowth.MovingRadical
