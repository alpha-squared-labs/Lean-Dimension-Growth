/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldGoodSection
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldSpacePoints
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.GenericFourfoldPlanes

/-! The contained linear spaces of ambient codimension two in the short-section counts for cubic
fivefolds and sixfolds. One full-rank nonruled surface meets each of them in a line. A single
point on this line is enough to bound its number of parents. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def cubicCodimTwoSpaces {k : Type} [Field k] {d : ℕ} (F : Poly k (d+3)) :=
  {U : Submodule k (Vec k (d+3)) | finrank k U = d+1 ∧ ∀ x ∈ U, eval x F = 0}

/-- Uniform in the cubic, the field and the ambient dimension. A line
on the chosen full-rank section contains a nonvertex point even when
the ambient cubic has a positive-dimensional projective vertex. -/
theorem normalCubic_codimTwoSpaces :
    ∃ C > (0:ℝ), ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ) (F : Poly k (d+3)),
      F.IsHomogeneous 3 → Irreducible F → 4 ≤ effective F → dimAtMost (singularCone F) d →
      CardBound (cubicCodimTwoSpaces F) C := by
  obtain ⟨a,ha,lines⟩ := nonruledSurfaceLines_count
  refine ⟨a*6,by positivity,?_⟩
  intro k _ _ _ d F hom irr rank sing
  obtain ⟨J,inj,geo,_,full,nr⟩ := exists_nonruledSurfaceSection (by omega) F hom irr rank (by simpa using sing)
  let G := linearPullback J F
  let parents (W : surfaceLines G) := {U ∈ cubicCodimTwoSpaces F | W.val.map J ≤ U}
  apply cardBound_of_set_cover (lines k G (homogeneous_linearPullback J hom) geo nr) _ parents _ (by norm_num : (0:ℝ) ≤ 6)
  · intro W
    obtain ⟨w,hw,nw⟩ := exists_nonvertex_in_subspace (F := G) W.val (by rw [full,W.property.1]; decide)
    have original : polar F (J w) ≠ 0 := fun z ↦ nw (by rw [show G = _ from rfl,polar_linearPullback,z,map_zero])
    obtain ⟨fin,cap⟩ := cubicLinearSpaces_through_nonvertex hom irr (J w) original
    have sub : parents W ⊆ {U : Submodule k (Vec k (d+3)) | finrank k U = d+1 ∧ J w ∈ U ∧ ∀ x ∈ U, eval x F = 0} :=
      fun U h ↦ ⟨h.1.1,h.2 ⟨w,hw,rfl⟩,h.1.2⟩
    exact ⟨fin.subset sub,by exact_mod_cast (Set.ncard_le_ncard sub fin).trans cap⟩
  · intro U hu
    exact ⟨⟨U.comap J,codimTwo_surfaceTrace hom J inj geo hu.1 hu.2⟩,hu,Submodule.map_le_iff_le_comap.mpr le_rfl⟩

theorem normalCubic_codimTwoPointCount (K : Type) [Field K] [NumberField K] (d : ℕ) :
    ∃ C > (0:ℝ), ∀ (F : Poly (Alg K) (d+3)), F.IsHomogeneous 3 → Irreducible F →
      4 ≤ effective F → dimAtMost (singularCone F) d → ∀ B ≥ (1:ℝ),
      CardBound (atHeight {p : Point K (d+3) | ∃ U ∈ cubicCodimTwoSpaces F,
        extendVec (algebraMap K (Alg K)) p.rep ∈ U} B) (C*B^(d+1)) := by
  obtain ⟨a,ha,parents⟩ := normalCubic_codimTwoSpaces
  obtain ⟨b,hb,each⟩ := geometricLinearSpace_height_count K
  refine ⟨a*b^(d+1),by positivity,?_⟩
  intro F hom irr rank sing B hB
  let pts (U : cubicCodimTwoSpaces F) := atHeight {p : Point K (d+3) | extendVec (algebraMap K (Alg K)) p.rep ∈ U.val} B
  rw [mul_assoc,← mul_pow]
  apply cardBound_of_set_cover (parents _ d F hom irr rank sing) _ pts _ (pow_nonneg (by positivity) (d+1))
  · intro U
    simpa only [U.property.1] using each _ (Alg K) U.val B hB
  · rintro p ⟨⟨U,h,mem⟩,height⟩
    exact ⟨⟨U,h⟩,mem,height⟩

/-- Away from one proper cut of uniformly bounded degree, at most
six contained spaces of ambient codimension three pass through each
geometric point. -/
theorem normalCubic_genericCodimThree :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ) (F : Poly k (d+4)),
      F.IsHomogeneous 3 → Irreducible F → 4 ≤ effective F → dimAtMost (singularCone F) (d+1:ℕ) →
      ∃ (r : ℕ) (G : Poly k (d+4)), 0 < r ∧ r ≤ D ∧ G.IsHomogeneous r ∧ ¬ F ∣ G ∧
        ∀ x, eval x F = 0 → eval x G ≠ 0 →
          (cubicCodimThreeThrough F x).Finite ∧ (cubicCodimThreeThrough F x).ncard ≤ 6 := by
  obtain ⟨C,_,spaces⟩ := normalCubic_codimTwoSpaces
  refine ⟨5+⌈C⌉₊*2,?_⟩
  intro k _ _ _ d F hom irr rank sing
  obtain ⟨finite,count⟩ := spaces k (d+1) F hom irr rank sing
  exact cubic_genericCodimThree_of_boundedMaximalSpaces hom irr rank finite
    (Nat.cast_le.mp (count.trans (Nat.le_ceil C)))

end DimensionGrowth
