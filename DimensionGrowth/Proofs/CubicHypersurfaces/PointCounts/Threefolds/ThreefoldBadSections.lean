/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBadHyperplanes
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SectionSurfacePoints
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines

/-! Points on the bad short hyperplane sections in the cubic threefold count.
The plane contribution is paid once on the threefold. The remaining
components are counted in the original projective four-space. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- For D⁴ ≤ AB the union of all bad sections costs O(B^(3+ε)).
The estimate on integral surfaces of degrees two and three is used
with its original height and with constants uniform in the surface. -/
theorem cubicThreefold_badSectionPoints (K : Type) [Field K] [NumberField K] (A ε : ℝ)
    (hA : 1 ≤ A) (hε : 0 < ε)
    (surfaces : ∀ δ, 2 ≤ δ → δ ≤ 3 → varietyEstimate K 4 δ (· = 2) ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) 5), F.IsHomogeneous 3 → Irreducible F →
      4 ≤ effective F → dimAtMost (singularCone F) 2 → ∀ B D : ℝ, 2 ≤ B → 1 ≤ D → D^4 ≤ A * B →
      CardBound (atHeight {q : Point K 5 | eval (extendVec (algebraMap K (Alg K)) q.rep) F = 0 ∧
        ∃ U : Submodule K (Vec K 5), finrank K U = 4 ∧ planeHeight U ≤ D ∧
          badSurfaceSection F (baseSpace U) ∧ q ∈ linearPoints U} B) (C * B^(3+ε)) := by
  classical
  obtain ⟨L, hL, planes⟩ := threefold_containedPlanePoints K
  obtain ⟨E, hE, hyperplanes⟩ := threefold_badHyperplanes_count K
  obtain ⟨M, hM, offPlanes⟩ := sectionOffPlanes_height_count K ε hε surfaces
  refine ⟨L + E*A*M, add_pos hL (mul_pos (mul_pos hE (zero_lt_one.trans_le hA)) hM), ?_⟩
  intro F hom irr rank sing B D hB hD cap
  have unit : 1 ≤ B := by linarith
  have pb := zero_lt_one.trans_le unit
  let family := {U : Submodule K (Vec K 5) | finrank K U = 4 ∧ planeHeight U ≤ D ∧
    badSurfaceSection F (baseSpace U)}
  let parts (U : family) := atHeight (sectionOffPlanes K F (baseSpace U.val)) B
  have each (U : family) : CardBound (parts U) (M*B^(2+ε)) := by
    have dim := (baseSpace_finrank U.val).trans U.property.1
    exact offPlanes F _ hom dim (irreducibleCubic_properHyperplane F hom irr _ dim) B hB
  have counted := cardBound_of_set_cover (hyperplanes F hom irr rank sing D hD) (⋃ U, parts U) parts
    (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity) each
  have budget : E*D^4*(M*B^(2+ε)) ≤ (E*A*M)*B^(3+ε) := calc
    _ ≤ E*(A*B)*(M*B^(2+ε)) := by gcongr
    _ = _ := by
      rw [show (3:ℝ)+ε = (2+ε)+1 by ring, Real.rpow_add pb (2+ε) 1, Real.rpow_one]
      ring
  have linear := (planes F hom irr rank sing B unit).weaken
    (show L*B^3 ≤ L*B^(3+ε) by rw [← Real.rpow_ofNat B 3]; gcongr; linarith)
  refine ((linear.union (counted.weaken budget)).subset ?_).weaken (add_mul ..).symm.le
  rintro q ⟨⟨van, U, dim, short, bad, inside⟩, height⟩
  let x := extendVec (algebraMap K (Alg K)) q.rep
  have mem : x ∈ baseSpace U := Submodule.subset_span ⟨q.rep, inside, rfl⟩
  by_cases onPlane : ∃ W ∈ sectionPlanes F (baseSpace U), x ∈ W
  · obtain ⟨W, hW, onW⟩ := onPlane
    exact Or.inl ⟨⟨W, ⟨hW.1, le_top, hW.2.2⟩, onW⟩, height⟩
  · let u : family := ⟨U, dim, short, bad⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨u, ⟨mem, van, fun W hW h ↦ onPlane ⟨W, hW, h⟩⟩, height⟩)

end DimensionGrowth
