/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldPencilMoving
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldPencilRankSix
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import Mathlib.Algebra.MvPolynomial.Funext

/-! Exhaustion of the projective six-space span in the cubic sevenfold classification.
A small Gauss cone forces a second maximal singular component,
linear of projective dimension four. The established linear branch
then recognizes the rank-one-normal determinant section. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem smallGauss_pencilContradiction {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) (eff : 8≤effective F)
    (on : ∀ z,eval z F=0 → (hessian F z).rank≤6) (P : Pencil k 7)
    (model : P.hasModel F) (minimum : P.minRank 3)
    (p : Vec k 2) (four : 4≤(P.matrix p).rank)
    (common : 10≤2*(P.matrix p).rank+finrank k P.commonRadical) : False := by
  have cap (u : Vec k 2) : (P.matrix u).rank≤4 := by
    by_contra! high
    obtain ⟨⟨v,six⟩,_,_⟩ := P.sevenfold_highMember_vertex hom on eff model minimum u high
    exact P.smallGauss_noRankSix hom on model minimum v six
  have r4 := four.antisymm (cap p)
  have active := P.sevenfold_commonActiveDimension hom on model minimum
  obtain ⟨R,onto,values⟩ := model
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod] : finrank k (Vec k 9)=finrank k (Vec k 7 × Vec k 2))).mpr onto
  let E := LinearEquiv.ofBijective R ⟨inj,onto⟩
  let J := E.symm.toLinearMap
  have right (u) : R (J u)=u := E.apply_symm_apply u
  let L := J.comp (LinearMap.inl k (Vec k 7) (Vec k 2))
  let N := J.comp (LinearMap.inr k (Vec k 7) (Vec k 2))
  have linj : Function.Injective L := fun u v eq ↦ congrArg Prod.fst (E.symm.injective eq)
  let D := Fintype.linearCombination k fun i ↦ pderiv i F
  have size := (Submodule.equivMapOfInjective L linj P.commonRadical).finrank_eq.symm
  have orig : effective F+finrank k D.ker=9 := (vertex_kernel_rank F).2
  obtain ⟨_,⟨a,ha,rfl⟩,nz⟩ := Set.not_subset.mp (show ¬P.commonRadical.map L≤D.ker from fun incl ↦ by
    have bound : finrank k P.commonRadical≤finrank k D.ker := size ▸ Submodule.finrank_mono incl
    omega)
  let Q := polar F (L a)
  have test : linearPullback N Q≠0 := by
    intro zero
    apply nz
    change Q=0
    apply MvPolynomial.funext
    intro z
    obtain ⟨⟨x,t⟩,rfl⟩ := E.symm.surjective z
    have away := P.commonRadical_fibrePolar hom R values J right ha x t
    have atN := (eval_linearPullback N t Q).symm
    exact away.trans (atN.trans (zero ▸ map_zero _))
  obtain ⟨t,openT,top⟩ := P.maximalMember_avoiding _ test
  have lower := four.trans (top p)
  have activeT : eval (J (0,t)) Q≠0 := fun eq ↦ openT ((eval_linearPullback N t Q).trans eq)
  have ker := P.activeMember_commonKernel hom on R values J right t (by omega) a ha activeT
  have dims := (P.matrix t).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun,ker] at dims
  have impossible {r a e : ℕ} (bound : r≤4) (nullity : r+a=7) (eight : 8≤e) (few : e+a≤10) : False := by omega
  exact impossible (cap t) dims eff active

/-- If the projective six-space is the span of a maximal singular
fourfold and there is no maximal linear four-space, the Gauss cone
of the original nine-variable cubic has affine dimension at least six. -/
theorem sevenfold_sixSpaceSpan_largeGauss (hilbert : Claim.quadraticIdealOfSpan)
    {K : Type} [Field K] [CharZero K] {F : Poly K 9} (geo : geoForm 3 F) (large : 8≤effective F)
    (sing : affineDim (singularCone (geometric F))=5) (span : spanCase F 2) (nonlinear : ¬spanCase F 4) :
    6≤affineDim (gaussCone (geometric F)) := by
  by_contra low
  have image : affineDim (gaussCone (geometric F))≤5 := ENat.WithBot.lt_add_one_iff.mp (lt_of_not_ge low)
  have hom : (geometric F).IsHomogeneous 3 := geo.1.map _
  obtain ⟨Z,hZ,width⟩ := span
  have dim : finrank (Alg K) (Submodule.span (Alg K) Z)=7 := by omega
  obtain ⟨P,model,minimum⟩ : ∃ P : Pencil (Alg K) 7,P.hasModel (geometric F) ∧ P.minRank 3 := by
    let hasFrame (m : ℕ) := ∃ P : Pencil (Alg K) m,P.hasModel (geometric F) ∧ P.minRank 3
    exact (congrArg hasFrame dim).mp
      (codimensionTwoSpan_geometricPencil hilbert hom hZ (d:=5) (by simpa using sing) (by decide) width)
  obtain ⟨p,_,lower,common,_⟩ := sevenfold_pencil_maximalRadicals geo.1 sing nonlinear P model minimum
  exact smallGauss_pencilContradiction hom ((effective_baseChange (E:=Alg K) F).symm ▸ large)
    (cubicGaussImage_hessianRank hom geo.2 (dimAtMost_of_affineDim_le _ (d:=5) image))
    P model minimum p lower common

end DimensionGrowth
