/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareProperCentralSection
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareProperCentralSection
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareJointHeightBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryDoubleSections
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryExceptionalSlopes
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Algebra.MvPolynomial.Funext

/-! In a binary slope hyperplane, remove its central linear factor if
necessary. A squared factor makes the whole section tangent along the
centre. The singular codimension then permits just one tangent hyperplane. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates.SquareFrame

private theorem linearFactor_or_witness {K : Type} [Field K] [Infinite K] {n : ℕ} (L G : Poly K n)
    (lin : L.IsHomogeneous 1) (nl : L≠0) : L∣G ∨ ∃ w : Vec K n,eval w L=0 ∧ eval w G≠0 := by
  by_cases existsPoint : ∃ w : Vec K n,eval w L=0 ∧ eval w G≠0
  · exact Or.inr existsPoint
  obtain ⟨v,eq⟩ := homogeneous_one lin
  have nv : v≠0 := fun z ↦ nl (by simp [eq,z,linForm])
  left;rw [eq]
  exact linForm_dvd_of_vanish v nv G (fun x h ↦ by by_contra ne; exact existsPoint ⟨x,by simpa [eq,linForm,dotProduct] using h,ne⟩)

/-- On a nontangent slope the points off the radial kernel satisfy one
geometrically integral quadratic or cubic, in any original-field frame. -/
theorem sourceHyperplane_residual {K : Type} [Field K] [NumberField K] {n r : ℕ} {F : Poly K n}
    {U : Submodule K (Vec K n)} (M : SquareFrame F U) (three : finrank K U=3) (hom : F.IsHomogeneous 3)
    (s : Point K 2) (regular : M.sourceHyperplane s∉binaryDoubleSections F M.L.ker)
    (b : Basis (Fin r) K (M.sourceHyperplane s)) :
    ∃ (d : ℕ) (R : Poly K r),(d=2 ∨ d=3) ∧ geoForm d R ∧ ∀ v,
      (∃ a : K,a≠0 ∧ M.L (frameEmbedding b v)=a • s.rep) → eval (frameEmbedding b v) F=0 → eval v R=0 := by
  classical
  let E := frameEmbedding b
  let G := linearPullback E F
  have hG : G.IsHomogeneous 3 := homogeneous_linearPullback E hom
  obtain ⟨j,L,P,nj,lin,nl,onto,val,rad,form⟩ := slopeTranslationChart M three s b
  rcases linearFactor_or_witness L G lin nl with ⟨R,fac⟩|⟨w,zero,live⟩
  swap
  · refine ⟨3,G,Or.inr rfl,surjectiveQuotient_geoForm P onto (pencilVariable_geo 2 L G lin hG nl zero live) form,?_⟩
    intro v _ hit;exact (eval_linearPullback E v F).trans hit
  have hR : R.IsHomogeneous 2 := by
    have eq : homogeneousComponent 3 (R*L)=R*L := homogeneousComponent_eq_self (by rwa [mul_comm,←fac])
    rw [component_mul_form lin,ite_eq_left (by decide)] at eq
    have same : homogeneousComponent 2 R=R := mul_right_cancel₀ nl eq
    exact same ▸ homogeneousComponent_isHomogeneous ..
  rcases linearFactor_or_witness L R lin nl with ⟨Q,double⟩|⟨w,zero,live⟩
  · exfalso;apply regular
    have inside : M.L.ker≤M.sourceHyperplane s := fun x hx ↦ (M.sourceHyperplane_eq s x).mpr (by rw [show M.L x=0 from hx];simp)
    refine ⟨(M.sourceHyperplane_rank_height s).1,inside,?_⟩
    intro z hz
    let x := b.equivFun ⟨z,inside hz⟩
    have ex : E x=z := by simp [E,frameEmbedding,x]
    have lz : eval x L=0 := by rw [val,ex,show M.L z=0 from hz];rfl
    have sg : x∈singularCone G := by rw [fac,double];exact ⟨by simp [lz],fun i ↦ by simp [lz]⟩
    have on := (singular_linearPullback_iff E F x).mp sg
    rw [ex] at on
    refine ⟨on.1,fun y hy ↦ on.2 y ⟨b.equivFun ⟨y,hy⟩,by simp [E,frameEmbedding]⟩⟩
  · refine ⟨2,R,Or.inl rfl,?_,?_⟩
    · have original := pencilVariable_geo 1 L R lin hR nl zero live
      apply surjectiveQuotient_geoForm P onto original
      let L' : Poly K (r+1) := rename Fin.succ L
      let R' : Poly K (r+1) := rename Fin.succ (L^1)*X 0+rename Fin.succ R
      have identity : L'*R'=L'*linearPullback P R := by
        apply MvPolynomial.funext
        intro x
        have read := form x
        change eval x (rename Fin.succ (L^2)*X 0+rename Fin.succ G)=eval (P x) G at read
        rw [fac] at read
        simp only [map_add,map_mul,map_pow,eval_X,eval_rename] at read
        rw [rad] at read
        simp only [L',R',map_mul,map_add,eval_X,eval_rename,pow_one,eval_linearPullback]
        change eval (Fin.tail x) L * (eval (Fin.tail x) L*x 0+eval (Fin.tail x) R)=eval (Fin.tail x) L*eval (P x) R
        change eval (Fin.tail x) L^2*x 0 + eval (Fin.tail x) L * eval (Fin.tail x) R = eval (Fin.tail x) L * eval (P x) R at read
        linear_combination read
      have nz : L'≠0 := fun h ↦ nl (rename_injective _ (Fin.succ_injective _) (h.trans (map_zero (rename Fin.succ)).symm))
      have same := mul_left_cancel₀ nz identity
      intro x;exact (congrArg (eval x) same).trans (eval_linearPullback P x R)
    · rintro v ⟨a,na,eq⟩ hit
      have on : eval v G=0 := (eval_linearPullback E v F).trans hit
      rw [fac,map_mul] at on
      exact (mul_eq_zero.mp on).resolve_left (by rw [val,eq];exact mul_ne_zero na nj)

/-- At most one original hyperplane can have a squared central factor.
The witness of nonsingularity on the central kernel is over the original field. -/
theorem exists_tangentCover {K : Type} [Field K] [NumberField K] {n : ℕ} {F : Poly K n}
    {U : Submodule K (Vec K n)} (M : SquareFrame F U) (cod : singularCodim F 3) :
    ∃ W : Submodule K (Vec K n),finrank K W+1=n ∧
      ∀ s : Point K 2,M.sourceHyperplane s∈binaryDoubleSections F M.L.ker → M.sourceHyperplane s=W := by
  obtain ⟨e,de,size⟩ := cod
  have rk := M.L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr M.onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
  have dim : affineDim (singularCone (geometric F))<(finrank K M.L.ker:WithBot ℕ∞) := by
    rw [de];exact_mod_cast (show e<finrank K M.L.ker by omega)
  obtain ⟨z,hz,ns⟩ := rationalWitness M.L.ker dim
  by_cases has : ∃ s : Point K 2,M.sourceHyperplane s∈binaryDoubleSections F M.L.ker
  swap
  · let s := Projectivization.mk K (![1,0]:Vec K 2) (by intro h;exact one_ne_zero (congrFun h 0))
    exact ⟨M.sourceHyperplane s,(M.sourceHyperplane_rank_height s).1,fun s hs ↦ (has ⟨s,hs⟩).elim⟩
  obtain ⟨s₀,h₀⟩ := has
  have vanish := (h₀.2.2 z hz).1
  have nz : gradientAt F z≠0 := fun zero ↦ ns ⟨vanish,fun i ↦ congrFun zero i⟩
  let W := (dotProductEquiv K _ (gradientAt F z)).ker
  have rank := ((dotProductEquiv K _ (gradientAt F z)).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr nz)).trans (finrank_fin_fun K)
  refine ⟨W,rank,fun s hs ↦ Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · intro v hv;change gradientAt F z ⬝ᵥ v=0;exact (dotProduct_comm ..).trans ((hs.2.2 z hz).2 v hv)
  · have := hs.1;change finrank K (M.sourceHyperplane s)=finrank K (dotProductEquiv K _ (gradientAt F z)).ker;omega

end DimensionGrowth.BinaryOutputCoordinates.SquareFrame
