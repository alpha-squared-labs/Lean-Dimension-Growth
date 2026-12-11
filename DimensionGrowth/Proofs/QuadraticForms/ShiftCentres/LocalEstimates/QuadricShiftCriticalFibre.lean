/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftCriticalPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests

/-! A third-order Hessian minor cuts the affine enclosure of a nonzero
critical normal fibre properly. This gives the additional dimension
drop at transverse rank three. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- A polynomial vanishing on W and nonzero somewhere in a containing
affine space drops its possible dimension by one. -/
theorem affineFibre_properPolynomial [Infinite k] (W : Set (Vec k n)) (p : Vec k n)
    (U : Submodule k (Vec k n)) {d : ℕ} (size : finrank k U ≤ d+1) (inside : ∀ x ∈ W, x-p ∈ U)
    (P : Poly k n) (zero : ∀ x ∈ W, eval x P=0) (proper : ∃ u ∈ U, eval (p+u) P≠0) :
    dimAtMost W d := by
  by_cases small : finrank k U ≤ d
  · have bound := fibreDimension_of_sub_mem U W (fun x hx z hz ↦ by
      rw [show x-z=(x-p)-(z-p) by abel]; exact U.sub_mem (inside x hx) (inside z hz))
    exact dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost bound).trans (by exact_mod_cast small))
  let b := (finBasisOfFinrankEq k U (show finrank k U = d+1 by omega)).equivFun
  let J := U.subtype.comp b.symm.toLinearMap
  have reconstruct (u : U) : J (b u) = u.val := congrArg Subtype.val (b.symm_apply_apply u)
  let Q := linearPullback J (affineTranslate p P)
  have value (v) : eval v Q = eval (J v+p) P := (eval_linearPullback ..).trans (affineTranslate_eval ..)
  have nz : Q≠0 := by
    obtain ⟨u,hu,ne⟩ := proper
    intro eq
    have atPoint := value (b ⟨u,hu⟩)
    rw [eq,map_zero,reconstruct,add_comm] at atPoint
    exact ne atPoint.symm
  let Z := {v | eval v Q=0}
  let coords (i : Fin n) : Poly k ((d+1)+0) := C (p i)+rename (Fin.castAdd 0) (linearPullback J (X i))
  have image : W ⊆ parametrizedImage Z coords := by
    intro x hx
    let u : U := ⟨x-p,inside x hx⟩
    have nu : J (b u)+p=x := by rw [reconstruct]; exact sub_add_cancel x p
    refine ⟨b u,show eval _ Q=0 by rw [value,nu]; exact zero x hx,Fin.elim0,?_⟩
    funext i
    change eval (Fin.append (b u) Fin.elim0) (C (p i)+rename (Fin.castAdd 0) (linearPullback J (X i)))=_
    rw [map_add,eval_C,eval_rename,show Fin.append (b u) Fin.elim0 ∘ Fin.castAdd 0 = b u from funext fun j ↦ Fin.append_left ..,
      eval_linearPullback,eval_X,add_comm]
    exact congrFun nu i
  apply dimAtMost_of_affineDim_le
  exact (affineDim_mono image).trans ((parametrizedImage_dimension Z coords).trans (by
    simpa only [Nat.cast_zero,add_zero] using affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d := d) nz)))

variable [NeZero (2:k)]

/-- In the nonzero critical normal fibre an active cross block can be
kept unchanged while a displacement in A makes a third-order minor
nonzero. -/
theorem lowHessian_criticalNeighbour [Infinite k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H 3) (span : finrank k S+3=n)
    (full : effective F=n) (large : 9≤n) (p : Vec k n) (hp : p∈H) (off : p∉S)
    (low : (hessian F p).rank ≤ 2) (critical : ∀ a ∈ A, hessian F p *ᵥ a=0)
    {s : Vec k n} (hs : s∈S) (active : hessian F p *ᵥ s ≠ 0) :
    ∃ a ∈ A, 3 ≤ (hessian F (p+a)).rank := by
  obtain ⟨aS,_,_,y,Q,_,sym,hyper,grad,rad,rank⟩ := flag
  let J := S ⊔ k ∙ p
  let M := hessian F p
  let ℓ := dotProductEquiv k (Fin n) (M *ᵥ s)
  have dimJ : finrank k J+2=n := by rw [show finrank k J = _ from Submodule.finrank_sup_span_singleton off]; omega
  have dimℓ := Module.Dual.finrank_ker_add_one_of_ne_zero (show ℓ ≠ 0 from (dotProductEquiv _ _).map_ne_zero_iff.mpr active)
  rw [finrank_fin_fun] at dimℓ
  have outside : ¬ℓ.ker ≤ J := fun h ↦
    (not_le_of_gt (show finrank k J < finrank k ℓ.ker by omega)) (Submodule.finrank_mono h)
  obtain ⟨w,hw,out⟩ := Set.not_subset.mp (show ¬(ℓ.ker : Set (Vec k n)) ⊆ (J : Set (Vec k n)) from outside)
  have ann (a : Vec k n) (ha : a∈A) : J ≤ (hessian F a).mulVecLin.ker := by
    apply sup_le _ ((Submodule.span_singleton_le_iff_mem ..).mpr ((cubicHessian_mul_swap hom a p).trans (critical a ha)))
    intro u hu
    change hessian F a *ᵥ u = 0
    rw [cubicHessian_mul_swap hom,normalGradient_hessianPair hom sym grad hu (aS ha)]
    have root : u ⬝ᵥ Q *ᵥ a = 0 := ((Set.ext_iff.mp rad a).mp ha).2 u hu
    rw [root,mul_zero,zero_smul]
  obtain ⟨a,ha,ne⟩ := criticalBinaryPolars_detect hom full A J (by omega) dimJ ann w out
  have iso : s ⬝ᵥ M *ᵥ s=0 := by
    change s ⬝ᵥ hessian F p *ᵥ s=0
    rw [cubicHessian_triple_swap hom p s s,normalGradient_hessianPair hom sym grad hs hs,dotProduct_smul,smul_eq_mul,
      show p ⬝ᵥ y=0 from (dotProduct_comm _ _).trans ((Set.ext_iff.mp hyper p).mp hp),mul_zero]
  have atP := lowHessian_crossHyperplane M (hessian_isSymm F p) low s iso active w hw w hw
  let N := hessian F (p+a)
  have add : N=M+hessian F a := by
    rw [show N=cubicHessianMap F (p+a) from (cubicHessianMap_apply hom _).symm,map_add,cubicHessianMap_apply hom,cubicHessianMap_apply hom]
  have fixed : N *ᵥ s = M *ᵥ s := by rw [add,add_mulVec,show hessian F a *ᵥ s=0 from ann a ha ((show S≤J from le_sup_left) hs),add_zero]
  refine ⟨a,ha,?_⟩
  by_contra! small
  change N.rank < 3 at small
  have cut := lowHessian_crossHyperplane N (hessian_isSymm F _) (by omega) s (fixed ▸ iso) (fixed ▸ active)
  have mem : w ∈ (dotProductEquiv k (Fin n) (N *ᵥ s)).ker := fixed ▸ hw
  have test := cut w mem w mem
  rw [add,add_mulVec,dotProduct_add,atP,zero_add] at test
  exact ne test

/-- The low-Hessian locus over a fixed nonzero critical parameter has
dimension at most dim A. The cubic and all the flags may be defined
over the algebraic closure of the original residue field. -/
theorem lowHessian_criticalNormalFibre [Infinite k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H 3) (span : finrank k S+3=n)
    (full : effective F=n) (large : 9≤n) (W : Set (Vec k n))
    (inside : ∀ h ∈ W, h ∈ H ∧ h ∉ sectionVertex F H ∧ (hessian F h).rank ≤ 2)
    (same : ∀ h ∈ W, ∀ p ∈ W, h-p ∈ S) (nonzero : ∀ p ∈ W, p ∉ S)
    (critical : ∀ p ∈ W, ∀ a ∈ A, hessian F p *ᵥ a = 0) : dimAtMost W (finrank k A) := by
  classical
  rcases W.eq_empty_or_nonempty with empty | ⟨p,hp⟩
  · exact Or.inl empty
  obtain ⟨U,contains,size,diff,_,inactive⟩ := lowHessian_normalFibre_enclosure hom flag W inside same p hp
  by_cases all : ∀ s ∈ S, hessian F p *ᵥ s = 0
  · exact fibreDimension_of_sub_mem A W (fun x hx z hz ↦ by
      rw [show x-z=(x-p)-(z-p) by abel]; exact inactive all (U.sub_mem (diff x hx) (diff z hz)))
  obtain ⟨s,hs,on⟩ := not_forall₂.mp all
  obtain ⟨a,ha,high⟩ := lowHessian_criticalNeighbour hom flag span full large p (inside p hp).1
    (nonzero p hp) (inside p hp).2.2 (critical p hp) hs on
  obtain ⟨rows,cols,nonzeroMinor⟩ := (flagFrame_rank_iff_minor _ 3).mp high
  let P := (Matrix.of fun i j ↦ pderiv (rows i) (pderiv (cols j) F)).det
  have value (x) : eval x P = ((hessian F x).submatrix rows cols).det := (eval x).map_det _
  apply affineFibre_properPolynomial W p U size diff P _ ⟨a,contains ha,(value _).symm ▸ nonzeroMinor⟩
  intro x hx
  rw [value]
  by_contra nz
  have high' := (flagFrame_rank_iff_minor (hessian F x) 3).mpr ⟨rows,cols,nz⟩
  exact (Nat.not_lt_of_ge (inside x hx).2.2) high'

end DimensionGrowth
