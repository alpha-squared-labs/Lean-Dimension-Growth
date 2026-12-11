/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.IsotropicPencilEssentialNormals
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilCommonRadical
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldPencilHighRoots
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldQuadricImageFactors
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryAllHeights

/-! In the normal coordinates attached to a common isotropic four-space,
a binary Veronese subsystem would give three independent common radical
vectors of the original six-variable pencil. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

omit [CharZero k] in
/-- The common kernel of a six-variable geometric pencil of minimum
rank three has dimension at most two. -/
theorem Pencil.six_minRank_commonRadical (P : Pencil k 6) (minimum : P.minRank 3) :
    finrank k P.commonRadical≤2 := by
  by_contra! high
  let t : Vec k 2 := ![1,0]
  have ne : t≠0 := fun eq ↦ one_ne_zero (congrFun eq 0)
  have rank := (P.matrix t).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at rank
  have lo := minimum t ne
  have cap : finrank k (P.matrix t).mulVecLin.ker≤3 := by omega
  have size : 3≤finrank k P.commonRadical := high
  have equal : P.commonRadical=(P.matrix t).mulVecLin.ker :=
    Submodule.eq_of_le_of_finrank_le (iInf_le _ t) (cap.trans size)
  have reg : P.regularModRadical := by
    refine ⟨t,ne,fun x ↦ ?_⟩
    change x∈(P.matrix t).mulVecLin.ker ↔ ∀ u,x∈(P.matrix u).mulVecLin.ker
    rw [←equal]
    exact Submodule.mem_iInf _
  obtain ⟨_,_,_,more,total⟩ := P.regularModRadical_rankDrop (by decide) minimum reg
  omega

/-- A rank-three cone relation is tested after arbitrary independent
linear combinations of the four target coordinates. -/
@[expose] def NormalForms.noConeRelation {E : Type} [Field E] (M : NormalForms E 4 4) : Prop :=
  ∀ c : Fin 3 → Vec E 4, LinearIndependent E c →
    let Q := (Fintype.linearCombination E M.outputs) ∘ c
    Q 0*Q 2≠Q 1^2

omit [IsAlgClosed k] [CharZero k] in
private theorem coneFactors_polar_zero {n : ℕ} (r : k) (a b : Poly k n)
    (x v : Vec k n) (ax : eval x a=0) (bx : eval x b=0) :
    eval x (polar (C r*a*b) v)=0 := by
  simp [polar,ax,bx,smul_eq_C_mul]

/-- In the normal frame obtained from the given pencil, each coefficient
direction whose quadratic vanishes to second order on the marked base
line lifts to a vector in the common radical of the pencil. -/
private theorem Pencil.normalFrame_radicalLift {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 6)
    (R : Vec k 8 →ₗ[k] Vec k 6 × Vec k 2) (J : (Vec k 6 × Vec k 2) →ₗ[k] Vec k 8)
    (M : NormalForms k 4 4) (L : Vec k 8 →ₗ[k] Vec k 4 × Vec k 4) (U : Submodule k (Vec k 4))
    (right : ∀ z,R (J z)=z) (frame : P.evaluationInFrame F R) (onto : Function.Surjective L)
    (values : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (inside : ∀ x,(L x).2=0 → ∃ w,x=J (w,0)) (base : ∀ w,(L (J (w,0))).2∈U) :
    ∃ w : Vec k 4 →ₗ[k] Vec k 6,Function.Injective w ∧ ∀ a,
      (∀ x∈U,∀ v,eval x (polar (Fintype.linearCombination k M.outputs a) v)=0) → w a∈P.commonRadical := by
  obtain ⟨H,inv⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let A := H.comp (LinearMap.inl k (Vec k 4) (Vec k 4))
  have ha (a) : L (A a)=(a,0) := LinearMap.congr_fun inv _
  let w := (LinearMap.fst k (Vec k 6) (Vec k 2)).comp (R.comp A)
  have read (a) : J (w a,0)=A a := by
    obtain ⟨u,eq⟩ := inside (A a) (congrArg Prod.snd (ha a))
    have ru : R (A a)=(u,0) := by rw [eq,right]
    have wu : w a=u := congrArg Prod.fst ru
    rw [wu]; exact eq.symm
  refine ⟨w,fun a b eq ↦ congrArg Prod.fst ((ha a).symm.trans ((congrArg L
    ((read a).symm.trans ((congrArg (fun u ↦ J (u,0)) eq).trans (read b)))).trans (ha b))),?_⟩
  intro a vanish
  change w a∈⨅ t : Vec k 2,(P.matrix t).mulVecLin.ker
  rw [Submodule.mem_iInf]
  intro t
  change (P.matrix t)*ᵥw a=0
  funext i
  let y : Vec k 6 := Pi.single i 1
  let z := J (0,t)
  let p := J (y,0)
  have upper := normalModel_mixedPair hom M L values p (A a) z (congrArg Prod.snd (ha a))
  have kill := vanish (L p).2 (base y) (L z).2
  rw [ha] at upper
  have zero : z ⬝ᵥ hessian F p *ᵥ A a=0 := upper.trans kill
  have lower := P.tangentLift_pair hom R frame J right z y (w a)
  rw [read,show R z=(0,t) from right _] at lower
  have perm : p ⬝ᵥ hessian F z *ᵥ A a=z ⬝ᵥ hessian F p *ᵥ A a := by
    rw [(hessian_isSymm F z).dotProduct_mulVec_comm,cubicHessian_mul_swap hom,
      (hessian_isSymm F _).dotProduct_mulVec_comm]
  change p ⬝ᵥ hessian F z *ᵥ A a=2*(y ⬝ᵥ (P.matrix t)*ᵥw a) at lower
  rw [perm,zero] at lower
  simpa [y] using (mul_eq_zero.mp lower.symm).resolve_left (by norm_num : (2:k)≠0)

/-- No independent three output combinations of the marked normal model
satisfy a rank-three quadric-cone relation. -/
theorem Pencil.isotropicFour_normalMarked {F : Poly k 8} (hom : F.IsHomogeneous 3) (eff : effective F=8)
    (P : Pencil k 6) (model : P.hasModel F) (minimum : P.minRank 3) (four : P.hasIsotropicFour) :
    ∃ M : NormalForms k 4 4,M.hasModel F ∧ M.hasMarkedPencilBase ∧ M.noConeRelation := by
  obtain ⟨R,J,M,L,U,right,frame,onto,values,inside,base,two,van⟩ := P.isotropicFour_normalFrames hom eff model four
  refine ⟨M,⟨L,onto,values⟩,⟨U,two,van,
    P.normalFrame_baseEssential hom minimum R J M L U right frame values base two⟩,?_⟩
  intro c independent
  dsimp only
  intro relation
  let D := Fintype.linearCombination k M.outputs
  let Q := D ∘ c
  have homQ (i) : (Q i).IsHomogeneous 2 := by
    rw [show Q i=∑ j,c i j • M.outputs j from Fintype.linearCombination_apply ..]
    exact (homogeneousSubmodule (Fin 4) k 2).sum_mem
      fun j _ ↦ (homogeneousSubmodule (Fin 4) k 2).smul_mem _ (M.quadratic j)
  have indQ : LinearIndependent k Q := independent.map' D (LinearMap.ker_eq_bot.mpr M.independent.fintypeLinearCombination_injective)
  obtain ⟨r,a,b,nr,_,_,q₀,q₁,q₂⟩ := threeQuadrics_coneFactors Q homQ indQ relation
  have roots (x) (hx : x∈U) : eval x a=0 ∧ eval x b=0 := by
    have baseQ (i) : eval x (Q i)=0 := by
      have each (j) : eval x (M.outputs j)=0 := congrFun (van x hx).1 j
      simp [Q,D,Fintype.linearCombination_apply,smul_eq_C_mul,each]
    have left := baseQ 0
    have right := baseQ 2
    simpa [q₀,q₂,nr] using And.intro left right
  obtain ⟨w,inj,rad⟩ := P.normalFrame_radicalLift hom R J M L U right frame onto values inside base
  have belongs (i : Fin 3) : w (c i)∈P.commonRadical := by
    apply rad
    intro x hx v
    obtain ⟨ax,bx⟩ := roots x hx
    change eval x (polar (Q i) v)=0
    fin_cases i
    · change eval x (polar (Q 0) v)=0
      rw [q₀,pow_two,←mul_assoc]; exact coneFactors_polar_zero r a a x v ax ax
    · change eval x (polar (Q 1) v)=0
      rw [q₁]; exact coneFactors_polar_zero r a b x v ax bx
    · change eval x (polar (Q 2) v)=0
      rw [q₂,pow_two,←mul_assoc]; exact coneFactors_polar_zero r b b x v bx bx
  have lower := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr belongs))
  change finrank k (Submodule.span k (Set.range (w ∘ c)))≤finrank k P.commonRadical at lower
  rw [finrank_span_eq_card (independent.map' w (LinearMap.ker_eq_bot.mpr inj)),Fintype.card_fin] at lower
  have upper := P.six_minRank_commonRadical minimum
  omega

theorem Pencil.isotropicFour_normalNoCone {F : Poly k 8} (hom : F.IsHomogeneous 3) (eff : effective F=8)
    (P : Pencil k 6) (model : P.hasModel F) (minimum : P.minRank 3) (four : P.hasIsotropicFour) :
    ∃ M : NormalForms k 4 4,M.hasModel F ∧ M.hasResidualBaseLine ∧ M.noConeRelation := by
  obtain ⟨M,pres,⟨U,two,van,_⟩,exclude⟩ := P.isotropicFour_normalMarked hom eff model minimum four
  exact ⟨M,pres,⟨U,two,van⟩,exclude⟩

/-- The normal model excluding all split rank-three cone relations is
available on the original equation, over the algebraic closure of any
fixed characteristic-zero ground field. -/
theorem isotropicPencil_geomNormalMarked {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (geo : geoForm 3 F) (pencil : pencilCase F 6 Pencil.hasIsotropicFour) :
    geomNormal F 4 4 (fun M ↦ M.hasMarkedPencilBase ∧ M.noConeRelation) := by
  obtain ⟨G,pg,L,onto,values⟩ := (pencilCase_effectivePresentation 6 Pencil.hasIsotropicFour F).mp pencil
  obtain ⟨P,eff,model,minimum,four⟩ := pg
  have hG := surjectiveQuotient_geoForm L onto geo values
  have form := P.isotropicFour_normalMarked (hG.1.map _) ((effective_baseChange G).trans eff) model minimum four
  exact ((geomNormal_effectivePresentation (fun M ↦ M.hasMarkedPencilBase ∧ M.noConeRelation) F).mpr
    ⟨G,⟨eff,form⟩,L,onto,values⟩).2

theorem isotropicPencil_geomNormalNoCone {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (geo : geoForm 3 F) (pencil : pencilCase F 6 Pencil.hasIsotropicFour) :
    geomNormal F 4 4 (fun M ↦ M.hasResidualBaseLine ∧ M.noConeRelation) := by
  obtain ⟨M,pres,⟨U,two,van,_⟩,exclude⟩ := isotropicPencil_geomNormalMarked geo pencil
  exact ⟨M,pres,⟨U,two,van⟩,exclude⟩

end DimensionGrowth
