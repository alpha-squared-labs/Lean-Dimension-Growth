/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.CubicScrollBlocks
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftProperIntersection
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import Mathlib.RingTheory.Nullstellensatz

/-! A linear projection whose centre misses the scroll preserves the
rank of the zero-block vertex. On its irreducible cubic hypersurface
image those translations force the corresponding first polars to vanish. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A projection with centre disjoint from the source keeps the full rank
of any space of translations preserving its cone. -/
theorem cubicProjection_translationRank {k : Type} [Field k] [IsAlgClosed k]
    {n m : ℕ} {S : Set (Vec k n)} (U : Submodule k (Vec k n))
    (stable : ∀ v∈U, ∀ x∈S, x+v∈S) (L : Vec k n →ₗ[k] Vec k m) {G : Poly k m}
    (hom : G.IsHomogeneous 3) (irr : Irreducible G) (avoid : ∀ x∈S, L x=0 → x=0)
    (image : L '' S={y | eval y G=0}) : effective G+finrank k U≤m := by
  classical
  have zeroG : eval (0 : Vec k m) G=0 := by simpa using hom.eval_smul (0 : k) (0 : Vec k m)
  have preimage : (0 : Vec k m)∈L '' S := (Set.ext_iff.mp image 0).mpr zeroG
  obtain ⟨x,hx,h0⟩ := preimage
  have origin : (0 : Vec k n)∈S := avoid x hx h0 ▸ hx
  let M := L.comp U.subtype
  have inj : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    exact Subtype.ext (avoid u.val (by simpa using stable u.val u.property 0 origin) hu)
  let D := Fintype.linearCombination k (fun i ↦ pderiv i G)
  have into : M.range≤D.ker := by
    rintro _ ⟨v,rfl⟩
    change polar G (L v.val)=0
    by_contra nz
    apply shiftCubic_not_dvd_translate G (L v.val) hom irr.ne_zero nz
    let J := Ideal.span {G}
    have prime : J.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
    have van : affineTranslate (L v.val) G∈vanishingIdeal k (zeroLocus k J) := by
      intro y hy
      have on : eval y G=0 := hy _ (Ideal.mem_span_singleton_self G)
      obtain ⟨z,hz,rfl⟩ := (Set.ext_iff.mp image y).mpr on
      change eval (L z) (affineTranslate (L v.val) G)=0
      rw [affineTranslate_eval,←L.map_add]
      exact (Set.ext_iff.mp image _).mp ⟨_,stable v.val v.property z hz,rfl⟩
    rw [vanishingIdeal_zeroLocus_eq_radical,prime.radical] at van
    exact Ideal.mem_span_singleton.mp van
  have rank : finrank k U≤finrank k D.ker :=
    (LinearMap.finrank_range_of_inj inj) ▸ Submodule.finrank_mono into
  have dimensions : effective G+finrank k D.ker=m := (vertex_kernel_rank G).2
  exact (Nat.add_le_add_left rank _).trans_eq dimensions

/-- For an irreducible homogeneous cubic image, the vertex obtained
from the scroll lies in the kernel of the directional derivative map. -/
theorem codimTwoScroll_projectionEffective {k : Type} [Field k] [IsAlgClosed k]
    {n m : ℕ} {S : Set (Vec k n)} (hn : 2≤n) (dim : affineDim S=↑(n-2)) (model : scroll S)
    (L : Vec k n →ₗ[k] Vec k m) {G : Poly k m} (hom : G.IsHomogeneous 3) (irr : Irreducible G)
    (avoid : ∀ x∈S, L x=0 → x=0) (image : L '' S={y | eval y G=0}) :
    effective G+n≤m+6 := by
  classical
  obtain ⟨U,size,stable⟩ := codimTwoScroll_translationSpace hn dim model
  have rank := cubicProjection_translationRank U stable L hom irr avoid image
  omega

/-- The actual bounded matrix projection of a codimension-two scroll
to a cubic hypersurface has at most five effective variables over the
ground field. Its vertex-free projective base thus has dimension ≤3. -/
theorem codimTwoScroll_projectionFiveVariables {K : Type} [Field K] {n m : ℕ}
    {I : Ideal (Poly K n)} {A : Matrix (Fin m) (Fin n) ℤ} {G : Poly K m}
    (hn : 2≤n) (target : m+1=n) (dim : affineDim (zeroLocus (Alg K) I)=↑(n-2))
    (model : scroll (zeroLocus (Alg K) I)) (geo : geoForm 3 G) (proj : projectionGeometry I A G) :
    effective G≤5 := by
  let L := (A.map (fun t ↦ (t : Alg K))).mulVecLin
  have bound := codimTwoScroll_projectionEffective (G:=geometric G) hn dim model L (geo.1.map _) geo.2 proj.1 proj.2.1
  rw [show effective (geometric G)=effective G from effective_baseChange (E:=Alg K) G] at bound
  omega

end DimensionGrowth
