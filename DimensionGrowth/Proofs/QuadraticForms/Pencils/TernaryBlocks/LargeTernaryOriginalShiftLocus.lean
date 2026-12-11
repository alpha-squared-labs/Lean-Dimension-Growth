/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryWideResidueRows
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankLocal
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.QuotientAdmissibleOpen

/-! The deleted hyperplane and the exceptional small Hessian ranks on
the original finite-field coordinates of `Claim.largeTernaryBlock`, including the vertex. -/

public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem largeTernary_originalLowHessian_of_six {m n : ℕ} (hm : 6 ≤ m) {k : Type} [Field k] [Fintype k]
    (char : 3<ringChar k) {F : Poly k n} (geo : geoForm 3 F) (eff : effective F=m+3)
    (shape : ternaryBlock F m false) : codimAtLeast {h | (hessian (geometric F) h).rank≤2} 5 := by
  let ι := algebraMap k (Alg k)
  have size : 3≤Fintype.card k := char.le.trans (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have nz (i : ℕ) (pos : 0 < i) (small : i ≤ 3) : (i:k)≠0 := fun van ↦
    (small.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec k i).mp van))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (3:k))⟩
  obtain ⟨G,L,J,M,B,c,split,poly,g,_,sym,det,bh,ch,ind,form⟩ := largeTernary_residueFrame size geo eff shape
  have sur : Function.Surjective L := fun x ↦ ⟨J x,split x⟩
  let P := (L.toMatrix'.map ι).mulVecLin
  have onto := geometricQuotient_surjective L sur
  have eq : geometric F=linearPullback P (geometric G) := poly ▸ linearPullback_baseChange ι L G
  let T (r : ℕ) := {h | (hessian (geometric G) h).rank=r}
  have stratum (r : ℕ) (hr : r≤2) : codimAtLeast (T r) 5 := by
    simpa [T,MovingEightOpposite.shiftCost,hr] using
      (largeTernary_residueGeometry_of_six hm size g.1 M sym det B bh c ch ind form).1 r
  have small := codimAtLeast_union (codimAtLeast_union (stratum 0 (by decide)) (stratum 1 (by decide))) (stratum 2 le_rfl)
  have sub : {h | (hessian (geometric F) h).rank≤2} ⊆ P ⁻¹' ((T 0 ∪ T 1) ∪ T 2) := by
    intro h hh
    change (hessian (geometric F) h).rank≤2 at hh
    have hom : (geometric G).IsHomogeneous 3 := g.1.map ι
    rw [eq,cubicHessian_rank_surjectivePullback P onto hom] at hh
    change ((hessian (geometric G) (P h)).rank=0 ∨ (hessian (geometric G) (P h)).rank=1) ∨ _
    exact (by change _ ∨ (hessian (geometric G) (P h)).rank=2; omega)
  exact codim_subset sub (codimAtLeast_surjectivePreimage P onto small) le_rfl

/-- The original-coordinate Hessian bound at the widths of the count for a large ternary quadratic block. -/
theorem largeTernary_originalLowHessian {m n : ℕ} (hm : 7 ≤ m) {k : Type} [Field k] [Fintype k]
    (char : 3<ringChar k) {F : Poly k n} (geo : geoForm 3 F) (eff : effective F=m+3)
    (shape : ternaryBlock F m false) : codimAtLeast {h | (hessian (geometric F) h).rank≤2} 5 :=
  largeTernary_originalLowHessian_of_six (by omega) char geo eff shape

/-- Realize the same coordinate cut as an admissible geometric hyperplane
for both endpoints of the original lattice sum. -/
theorem largeTernary_admissibleMask {m n : ℕ} {k : Type} [Field k]
    (L : Vec k n →ₗ[k] Vec k (m+3)) (onto : Function.Surjective L) :
    ∃ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)),
      admissibleOpen H O (n+((m+3)+2)) ∧
      {x : Vec k n | geomGrid O x}={x | back (m:=m) (n:=3) (L x) 0≠0} := by
  let j := (0:Fin 3).natAdd m
  have mask := admissibleOpen_quotientPreimage L (coordinateHyperplane_admissibleOpen k j)
    (geometricQuotient_surjective L onto)
  refine ⟨_,_,mask,?_⟩
  ext x
  change ((L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin (extendVec (algebraMap k (Alg k)) x)) j≠0 ↔ (L x) j≠0
  rw [geometricQuotient_extendVec]
  exact map_ne_zero_iff _ (algebraMap k (Alg k)).injective

end DimensionGrowth
