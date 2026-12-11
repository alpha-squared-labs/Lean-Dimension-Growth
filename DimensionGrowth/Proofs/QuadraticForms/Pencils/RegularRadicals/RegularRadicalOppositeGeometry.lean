/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalLowHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryDiscriminant
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilDisplacementHessianBlocks
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalHessian
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeRows
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks

/-! Displacement ranks three and four on a positive-radical pencil.
A nonzero common radical direction has a nonzero Hessian image somewhere
on the open of full member rank. This forces a fifth minor of the original
Hessian in the full-effective space, in residue characteristic above three. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)] {n m N : ℕ}

private theorem oneRadicalHessian_onOpen {k : Type} [Field k] [Infinite k] [NeZero (2:k)] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (full : effective F=n) (A : Submodule k (Vec k n))
    (pos : 1≤finrank k A) {W : Poly k n} (openSet : W≠0) :
    ∃ z, eval z W≠0 ∧ 1≤finrank k (A.map (hessian F z).mulVecLin) := by
  obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp pos)
  have inj : Function.Injective (cubicHessianMap F) := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    rw [cubicHessianMap_ker hom]
    let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
    change finrank k D.ker=0
    have dims : effective F + finrank k D.ker=n := (vertex_kernel_rank F).2
    omega
  have nonzero : hessian F a ≠ 0 := by
    rw [←cubicHessianMap_apply hom]
    exact fun h ↦ na (inj (h.trans (map_zero _).symm))
  obtain ⟨i,j,entry⟩ : ∃ i j,hessian F a i j≠0 := by
    by_contra! zero
    exact nonzero (Matrix.ext fun i j ↦ zero i j)
  let l := (LinearMap.proj i).comp (hessian F a).mulVecLin
  have value (z) : eval z (functionalPolynomial l)=(hessian F a *ᵥ z) i := eval_functionalPolynomial l z
  have nl : functionalPolynomial l≠0 := by
    intro eq
    have atj := value (Pi.single j 1)
    rw [eq,map_zero,mulVec_single_one] at atj
    exact entry atj.symm
  obtain ⟨z,good⟩ : ∃ z : Vec k n,eval z (W*functionalPolynomial l)≠0 := by
    by_contra! no
    exact mul_ne_zero openSet nl (MvPolynomial.funext fun z ↦ (no z).trans (map_zero _).symm)
  rw [map_mul,value,cubicHessian_mul_swap hom] at good
  refine ⟨z,left_ne_zero_of_mul good,Submodule.one_le_finrank_iff.mpr ?_⟩
  intro bot
  have mem : hessian F z *ᵥ a ∈ A.map (hessian F z).mulVecLin := Submodule.mem_map_of_mem ha
  rw [bot,Submodule.mem_bot] at mem
  exact right_ne_zero_of_mul good (congrFun mem i)

omit [IsAlgClosed k] in
private theorem member_bound (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2))
    (model : ∀ v,eval v F=quad (P.matrix (R v).2) (R v).1+
      dot (fun i ↦ eval (R v).2 (P.b i)) (R v).1+eval (R v).2 P.C)
    (L : Vec k m →ₗ[k] Vec k n) (lift : ∀ w,R (L w)=(w,0)) (z : Vec k n) :
    (P.matrix (R z).2).rank + 2*finrank k
      (((P.matrix (R z).2).mulVecLin.ker.map L).map (hessian F z).mulVecLin) ≤ (hessian F z).rank := by
  let M := P.matrix (R z).2
  let H := hessian F z
  have inj : Function.Injective L := fun u v e ↦ congrArg Prod.fst ((lift u).symm.trans ((congrArg R e).trans (lift v)))
  have pair (u v : Vec k m) : L u ⬝ᵥ H *ᵥ L v=2*(u ⬝ᵥ M *ᵥ v) := by
    have h := P.pairing hom R model z (L u) (L v) (congrArg Prod.snd (lift u)) (congrArg Prod.snd (lift v))
    rwa [lift,lift] at h
  have rad : restrictedMatrixRadical H L.range=M.mulVecLin.ker.map L := by
    ext x
    rw [mem_restrictedMatrixRadical]
    constructor
    · rintro ⟨⟨v,rfl⟩,kill⟩
      refine ⟨v,?_,rfl⟩
      apply _root_.funext
      intro i
      have h := (pair (Pi.single i 1) v).symm.trans (kill _ (LinearMap.mem_range_self L _))
      simpa using (mul_eq_zero.mp h).resolve_left (NeZero.ne (2:k))
    · rintro ⟨v,hv,rfl⟩
      refine ⟨LinearMap.mem_range_self L _,?_⟩
      rintro _ ⟨w,rfl⟩
      change L w ⬝ᵥ H *ᵥ L v=0
      rw [pair,show M *ᵥ v=0 from hv,dotProduct_zero,mul_zero]
  have lower := restrictedMatrix_rank_lower H (hessian_isSymm F z) L.range
  dsimp only at lower
  rw [rad,LinearMap.finrank_range_of_inj inj,finrank_fin_fun,
    ←(Submodule.equivMapOfInjective L inj M.mulVecLin.ker).finrank_eq] at lower
  have sum := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at sum
  exact (show m-finrank k M.mulVecLin.ker=M.rank by omega) ▸ lower

/-- The geometric Hessian has rank at least five on a nonempty open
of the effective cubic. -/
theorem middleHessianCodim {F : Poly k (N+2)} (hom : F.IsHomogeneous 3)
    (eff : effective F=N+2) (P : Pencil k N) (model : P.hasModel F)
    (four : 4≤m) (active : m<N) (size : m+finrank k P.commonRadical=N)
    (peak : ∃ t : Vec k 2,(P.matrix t).rank=m) :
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
  obtain ⟨W,nw,openRank⟩ := pencilRank_principalOpen P Q (fun s ↦ ⟨J (0,s),congrArg Prod.snd (split _)⟩) t
  obtain ⟨z,good,images⟩ := oneRadicalHessian_onOpen hom eff A (by omega) nw
  have inside : A≤(P.matrix (R z).2).mulVecLin.ker.map L := Submodule.map_mono (iInf_le _ _)
  have gain := (Nat.add_le_add (openRank z good) (Nat.mul_le_mul_left 2
    (images.trans (Submodule.finrank_mono (Submodule.map_mono inside))))).trans (member_bound P hom R values L lift z)
  have high : 5≤(hessian F z).rank := by omega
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
    (four : 4≤m) (active : m<N) (size : m+finrank k P.commonRadical=N)
    (peak : ∃ t : Vec k 2,(P.matrix t).rank=m) (j : ℕ) :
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
      (lowHessianCodim hom P model floor (by omega) size peak)
  by_cases mid : j≤4
  · have cost : (if Even j then 9-2*j else 7-2*j)=1 := by
      have : j=3 ∨ j=4 := by omega
      rcases this with rfl|rfl <;> decide
    rw [cost]
    exact MovingEightOpposite.restrict_cost (fun h hh ↦ hh.2.le.trans mid)
      (middleHessianCodim hom eff P model four active size peak)
  have cost : (if Even j then 9-2*j else 7-2*j)=0 := by split <;> omega
  rw [cost]
  exact Or.inr ⟨Nat.zero_le _,(affineDim_mono (Set.subset_univ _)).trans_eq (by simp [affineDim_univ])⟩

end DimensionGrowth.RegularRadical
