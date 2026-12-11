/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalDimensions
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilEffectivePresentation
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.IndependentRadicalPolars
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalFrameProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldPencilActiveRoots
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyHessian
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilFullHessian

/-! Generic Hessian gains on the common tangent radical of an effective pencil. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem pencilRank_principalOpen {k : Type} [Field k] {n m : ℕ}
    (P : Pencil k m) (R : Vec k n →ₗ[k] Vec k 2) (onto : Function.Surjective R) (p : Vec k 2) :
    ∃ W : Poly k n, W≠0 ∧ ∀ z,eval z W≠0 → (P.matrix p).rank≤(P.matrix (R z)).rank := by
  obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor (P.matrix p) _).mp le_rfl
  let D := ((pencilPolynomial P).submatrix a b).det
  have val (t : Vec k 2) : eval t D=((P.matrix t).submatrix a b).det := by
    rw [show D=((pencilPolynomial P).submatrix a b).det from rfl,RingHom.map_det,←P.eval_matrix t]
    rfl
  obtain ⟨v,hv⟩ := onto p
  refine ⟨linearPullback R D,fun zero ↦ minor ?_,fun z nz ↦ (flagFrame_rank_iff_minor _ _).mpr ⟨a,b,?_⟩⟩
  · rw [←val,←hv,←eval_linearPullback,zero,map_zero]
  · rwa [eval_linearPullback,val] at nz

private theorem oneRadicalHessian_onOpen {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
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

private theorem twoRadicalHessians_onOpen {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F=n) (A : Submodule k (Vec k n))
    (two : 2≤finrank k A) {W : Poly k n} (openSet : W≠0) :
    ∃ z, eval z W≠0 ∧ 2≤finrank k (A.map (hessian F z).mulVecLin) := by
  obtain ⟨a,ha,b,hb,ind⟩ := radicalPolars_independent F A (by omega)
  obtain ⟨z,good,diff⟩ := quadraticPair_independentGradients (cubicPolar_homogeneous hom b)
    (cubicPolar_homogeneous hom a) ind openSet
  have grad (u : Vec k n) : gradientAt (polar F u) z=hessian F z *ᵥ u := by
    rw [cubicHessian_mul_swap hom,←cubicHessianMap_apply hom]
    ext i
    change eval z (pderiv i (polar F u))=_
    rw [(quadricHessian_spec (cubicPolar_homogeneous hom u)).2.1]
    simp [linForm,Matrix.mulVec,dotProduct]
    rfl
  rw [grad,grad] at diff
  have sub : Submodule.span k (Set.range ![hessian F z *ᵥ a,hessian F z *ᵥ b])≤A.map (hessian F z).mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact Submodule.mem_map_of_mem ha
    · exact Submodule.mem_map_of_mem hb
  have bound := Submodule.finrank_mono sub
  rw [finrank_span_eq_card diff,Fintype.card_fin] at bound
  exact ⟨z,good,bound⟩

/-- On a full effective presentation with positive common kernel, one or two
independent radical polars contribute twice to the rank of the full Hessian
while the tangent matrix retains its maximal rank. -/
theorem Pencil.regularRadical_hessianGain {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n m : ℕ}
    (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F=n)
    (model : P.hasModel F) (positive : 1≤finrank k P.commonRadical) (p : Vec k 2) :
    ∃ z, (P.matrix p).rank + 2*min 2 (finrank k P.commonRadical) ≤ (hessian F z).rank := by
  obtain ⟨R,onto,values⟩ := model
  obtain ⟨J,right⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (v) : R (J v)=v := LinearMap.congr_fun right v
  let L := J.comp (LinearMap.inl k (Vec k m) (Vec k 2))
  have lift (w) : R (L w)=(w,0) := split _
  have inj : Function.Injective L := fun a b eq ↦ congrArg Prod.fst ((lift a).symm.trans ((congrArg R eq).trans (lift b)))
  let A := P.commonRadical.map L
  have size : finrank k A=finrank k P.commonRadical := (Submodule.equivMapOfInjective L inj _).finrank_eq.symm
  let Q := (LinearMap.snd k (Vec k m) (Vec k 2)).comp R
  obtain ⟨W,nw,openRank⟩ := pencilRank_principalOpen P Q (fun t ↦ ⟨J (0,t),congrArg Prod.snd (split _)⟩) p
  obtain ⟨z,good,images⟩ : ∃ z,eval z W≠0 ∧ min 2 (finrank k P.commonRadical)≤finrank k (A.map (hessian F z).mulVecLin) := by
    by_cases two : 2 ≤ finrank k P.commonRadical
    · rw [min_eq_left two]
      exact twoRadicalHessians_onOpen hom full A (size ▸ two) nw
    have one : finrank k P.commonRadical=1 := by omega
    rw [one]; exact oneRadicalHessian_onOpen hom full A (size ▸ positive) nw
  have inside : A≤(P.matrix (R z).2).mulVecLin.ker.map L := Submodule.map_mono (iInf_le _ _)
  have bound := P.model_radicalHessianRank hom R values L lift z
  exact ⟨z,(Nat.add_le_add (openRank z good) (Nat.mul_le_mul_left 2
    (images.trans (Submodule.finrank_mono (Submodule.map_mono inside))))).trans bound⟩

/-- The Hessian lower bound survives the full original cone. In particular a
positive common radical on seven tangential coordinates always supplies an
eight-row Hessian minor, even when the geometric pencil does not descend. -/
theorem regularRadical_originalHessianRank {K : Type} [Field K] [CharZero K] {n m r : ℕ} {F : Poly K n}
    (geo : geoForm 3 F)
    (pencil : pencilCase F m fun P ↦ P.regularModRadical ∧ 1 ≤ finrank (Alg K) P.commonRadical ∧
      r ≤ m - finrank (Alg K) P.commonRadical + 2 * min 2 (finrank (Alg K) P.commonRadical)) :
    ∃ z, r ≤ (hessian (geometric F) z).rank := by
  obtain ⟨G,⟨P,eff,model,minimum,regular,positive,lower⟩,L,onto,values⟩ :=
    (pencilCase_effectivePresentation m _ F).mp pencil
  have hom := (surjectiveQuotient_geoForm L onto geo values).1
  have full : effective (geometric G)=m+2 := (effective_baseChange G).trans eff
  obtain ⟨p,_,_,_,size⟩ := P.regularModRadical_rankDrop (by decide) minimum regular
  have geoG : (geometric G).IsHomogeneous 3 := hom.map _
  obtain ⟨x,bound⟩ := P.regularRadical_hessianGain geoG full model positive p
  have rank : r≤(hessian (geometric G) x).rank := by omega
  let Q := (L.toMatrix'.map (algebraMap K (Alg K))).mulVecLin
  have sur : Function.Surjective Q := geometricQuotient_surjective L onto
  obtain ⟨J,right⟩ := Q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have split (u) : Q (J u)=u := LinearMap.congr_fun right u
  have ground : F=linearPullback L G := MvPolynomial.funext fun u ↦ (values u).trans (eval_linearPullback ..).symm
  have forward : geometric F=linearPullback Q (geometric G) := ground ▸ linearPullback_baseChange _ L G
  have back : geometric G=linearPullback J (geometric F) := MvPolynomial.funext fun u ↦ by
    rw [eval_linearPullback,forward,eval_linearPullback,split]
  have geoF : (geometric F).IsHomogeneous 3 := geo.1.map _
  rw [back,hessian_linearPullback J geoF] at rank
  exact ⟨J x,rank.trans ((Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..))⟩

/-- Every positive common radical gives at least one more Hessian row
than the tangential dimension in the original coordinates. -/
theorem regularRadical_originalHessian {K : Type} [Field K] [CharZero K] {n m : ℕ} {F : Poly K n}
    (geo : geoForm 3 F)
    (pencil : pencilCase F m fun P ↦ P.regularModRadical ∧ 1 ≤ finrank (Alg K) P.commonRadical) :
    ∃ z, m+1 ≤ (hessian (geometric F) z).rank := by
  obtain ⟨P,eff,model,minimum,regular,positive⟩ := pencil
  have small := P.commonRadical_finrank_le_three ((effective_baseChange F).trans eff) model
  exact regularRadical_originalHessianRank geo ⟨P,eff,model,minimum,regular,positive,by omega⟩

/-- Two common radical directions yield all m+2 effective rows. -/
theorem regularRadical_two_originalHessian {K : Type} [Field K] [CharZero K] {n m : ℕ} {F : Poly K n}
    (geo : geoForm 3 F)
    (pencil : pencilCase F m fun P ↦ P.regularModRadical ∧ finrank (Alg K) P.commonRadical=2) :
    ∃ z, m+2 ≤ (hessian (geometric F) z).rank := by
  obtain ⟨P,eff,model,minimum,regular,two⟩ := pencil
  exact regularRadical_originalHessianRank geo ⟨P,eff,model,minimum,regular,by omega,by omega⟩

/-- The witness already occurs in the original number-field coordinates on
the integer grid of side m+2. -/
theorem regularRadical_gridHessian {K : Type} [Field K] [CharZero K] {n m : ℕ} {F : Poly K n}
    (geo : geoForm 3 F)
    (pencil : pencilCase F m fun P ↦ P.regularModRadical ∧ 1 ≤ finrank (Alg K) P.commonRadical) :
    ∃ v : Fin n → Fin (m+2), m+1≤(hessian F (fun i ↦ ((v i).val : K))).rank :=
  cubicHessian_gridWitness geo.1 (regularRadical_originalHessian geo pencil)

end DimensionGrowth
