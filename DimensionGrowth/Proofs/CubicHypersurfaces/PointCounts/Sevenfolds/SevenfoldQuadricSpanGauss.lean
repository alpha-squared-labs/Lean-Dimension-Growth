/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldQuadricSecants
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldGeneralContact
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldSpaceIncidence
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A maximal four-dimensional singular quadric spanning a projective
five-space forces a Gauss cone of affine dimension at least six. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- In transverse rank five the linear Gauss contact spaces would
cover the eight-dimensional cubic cone by a set of singular secants of
dimension at most seven. -/
theorem sevenfold_quadricRankFive_largeGauss {F : Poly k 9} (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (sing : affineDim (singularCone F)=5) {A S H : Submodule k (Vec k 9)}
    (flag : normalFlag F A S H 5) (ds : finrank k S=6) (vertex : A=kernelSpace F) :
    6≤affineDim (gaussCone F) := by
  by_contra low
  have hr : finrank k H+1=9 := flag.2.2.1
  have radical : finrank k A+5=finrank k S := by obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := flag; exact e
  have da : finrank k A=1 := by omega
  obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp da.ge)
  obtain ⟨i,ai⟩ := Function.ne_iff.mp na
  have qdim := S.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at qdim
  let e := (finBasisOfFinrankEq k (Vec k 9 ⧸ S) (show finrank k (Vec k 9 ⧸ S)=3 by omega)).equivFun
  let N := e.toLinearMap.comp S.mkQ
  have ker : N.ker=S := by
    ext v
    change e (S.mkQ v)=0 ↔ v∈S
    rw [e.map_eq_zero_iff]; exact Submodule.Quotient.mk_eq_zero S
  let T := {z∈singularCone F \ (H:Set (Vec k 9)) | z i=0}
  have dimT : dimAtMost T 3 := sevenfold_normalizedSingular_dimension hom flag N ker da ha ai
  obtain ⟨B,dimB,contains⟩ := sevenfold_linearSingularBoundary (F:=F) sing.le S N ker
  obtain ⟨data⟩ := normalFlag_binaryOutputCoordinates hom flag (by omega)
  have span := data.rank_add_vertex
  have cap := (Submodule.finrank_le data.output.range).trans_eq (finrank_fin_fun k)
  obtain ⟨u,hu,nu⟩ := Set.not_subset.mp (show ¬S ⊓ sectionVertexSpace F H≤A from fun incl ↦ by
    have := Submodule.finrank_mono incl; omega)
  have np : polar F u≠0 := fun z ↦ nu (vertex.symm ▸ Submodule.subset_span (show u∈DimensionGrowth.vertex F from z))
  have proper (P : Poly k 9) (nz : P≠0) (small : P.totalDegree<3) : P∉Ideal.span {F} := by
    intro h
    have le := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp h) nz
    rw [hom.totalDegree irr.ne_zero] at le; omega
  obtain ⟨D,linear,nd,van⟩ := linearForm_on_proper_subspace H (fun h ↦ by
    rw [h,finrank_top,finrank_fin_fun] at hr; omega)
  have prime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have openP : polar F u*D∉Ideal.span {F} := fun h ↦ (prime.mem_or_mem h).elim
    (proper _ np ((cubicPolar_homogeneous hom u).totalDegree_le.trans_lt (by decide)))
    (proper _ nd (linear.totalDegree_le.trans_lt (by decide)))
  obtain ⟨x,out,nz,_,_,L,dl,contact⟩ := sevenfold_linearContact_onOpen hom irr
    (dimAtMost_of_affineDim_le _ (sing.le.trans (by decide : (5:WithBot ℕ∞)≤7)))
    low _ (vectorSum_dimension B T dimB dimT) _ openP
  rw [map_mul] at nz
  obtain ⟨t,z,th,ts,bs,leaves,zs,zh,zi,eq⟩ :=
    sevenfold_rankFive_contactSecant hom irr flag ds da ha ai hu.2 (left_ne_zero_of_mul nz)
      (fun h ↦ right_ne_zero_of_mul nz (van x h)) dl contact
  exact out ⟨t,contains (L ⊓ H) bs leaves t th ts,z,⟨⟨zs,zh⟩,zi⟩,eq⟩

/-- Over every characteristic-zero ground field the five-space span
of a maximal singular fourfold is incompatible with a small Gauss
image of the original integral sevenfold. -/
theorem sevenfold_quadricSpan_largeGauss {K : Type} [Field K] [CharZero K] {F : Poly K 9}
    (geo : geoForm 3 F) (rank : 8≤effective F) (sing : affineDim (singularCone (geometric F))=5)
    (span : spanCase F 3) : 6≤affineDim (gaussCone (geometric F)) := by
  by_contra low
  have image : affineDim (gaussCone (geometric F))≤5 := ENat.WithBot.lt_add_one_iff.mp (lt_of_not_ge low)
  obtain ⟨_,A,S,H,R,ds,flag,cases⟩ := sevenfold_quadricSpan_vertexCases geo rank image sing span
  have hom := geo.1.map (algebraMap K (Alg K))
  rcases cases with ⟨rfl,da,extra⟩ | ⟨rfl,vertex⟩
  · exact low (sevenfold_quadricRankFour_largeGauss hom geo.2
      (dimAtMost_of_affineDim_le _ (sing.le.trans (by decide : (5:WithBot ℕ∞)≤7))) flag ds da extra)
  · exact low (sevenfold_quadricRankFive_largeGauss hom geo.2 sing flag ds vertex)

end DimensionGrowth
