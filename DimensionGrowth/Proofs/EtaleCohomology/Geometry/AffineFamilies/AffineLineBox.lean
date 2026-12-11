/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineDilationPoints
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLines
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.DescentHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

/-! Uniform integral-box count on contained lines in the original affine
chart, and the rational points of linear components off these lines. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- The projective point with last coordinate one. -/
def integralChartPoint (x : Vec K n) : Point K (n+1) := dilationPoint 0 (one_ne_zero : (1:K) ≠ 0) x

theorem integralChartPoint_injective : Function.Injective (integralChartPoint (K := K) (n := n)) :=
  dilationPoint_injective 0 (one_ne_zero : (1:K) ≠ 0)

private theorem chartRepresentative (x : Vec K n) :
    ∃ u : Kˣ, (u:K) • Fin.snoc x 1 = (integralChartPoint x).rep := by
  obtain ⟨u,eq⟩ := Projectivization.exists_smul_eq_mk_rep K _ (dilationVector_ne_zero (0 : Vec K n) x one_ne_zero)
  exact ⟨u,by simpa only [integralChartPoint,dilationPoint,dilationVector,sub_zero,Fin.append_right_eq_snoc,
    Units.smul_def] using eq⟩

theorem integralChartPoint_ideal {I : Ideal (Poly K (n+1))} (hi : IsProjectiveIdeal I)
    {x : Vec K n} (hx : Fin.snoc x 1 ∈ zeroLocus K I) : integralChartPoint x ∈ idealPoints I := by
  obtain ⟨u,rep⟩ := chartRepresentative x
  change (integralChartPoint x).rep ∈ zeroLocus K I
  rw [← rep]; exact homogeneous_zeroLocus_smul I hi.1 hx (u:K)

theorem integralChartPoint_subspace (U : Submodule K (Vec K (n+1))) (x : Vec K n) :
    integralChartPoint x ∈ linearPoints U ↔ Fin.snoc x 1 ∈ U := by
  obtain ⟨u,rep⟩ := chartRepresentative x
  change (integralChartPoint x).rep ∈ U ↔ _
  rw [← rep]; exact U.smul_mem_iff u.ne_zero

omit [NumberField K] in
/-- In the last-coordinate affine chart, some coordinate separates all
points of a line, over any field. -/
theorem affineLine_injectiveCoordinate (U : Submodule K (Vec K (n+1))) (rank : finrank K U = 2) :
    ∃ i : Fin (n+1), Set.InjOn (fun x : Vec K n ↦ Fin.snoc (α := fun _ ↦ K) x 1 i)
      {x : Vec K n | Fin.snoc x 1 ∈ U} := by
  classical
  rcases ({x : Vec K n | Fin.snoc x 1 ∈ U}).eq_empty_or_nonempty with empty | ⟨x₀,hx₀⟩
  · refine ⟨Fin.last n,?_⟩
    rw [empty]; exact Set.injOn_empty _
  let π := (LinearMap.proj (Fin.last n)).comp U.subtype
  have onto : Function.Surjective π := fun b ↦ ⟨b • (⟨Fin.snoc x₀ 1,hx₀⟩ : U),by simp [π]⟩
  have dim := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self,rank] at dim
  have one : finrank K (LinearMap.ker π) = 1 := by omega
  obtain ⟨v,hv⟩ := (finrank_pos_iff_exists_ne_zero (R := K) (M := LinearMap.ker π)).mp (by omega)
  have nv : (v.val.val : Vec K (n+1)) ≠ 0 := fun h ↦ hv (Subtype.ext (Subtype.ext h))
  obtain ⟨i,ni⟩ := Function.ne_iff.mp nv
  let coord (x : Vec K n) := Fin.snoc (α := fun _ ↦ K) x 1 i
  refine ⟨i,?_⟩
  intro x hx y hy equal
  change coord x = coord y at equal
  let dx : U := ⟨Fin.snoc x 1 - Fin.snoc y 1,U.sub_mem hx hy⟩
  let w : LinearMap.ker π := ⟨dx,by simp [π,dx,LinearMap.mem_ker]⟩
  obtain ⟨b,eq⟩ := exists_smul_eq_of_finrank_eq_one one hv w
  have bi : b*v.val.val i = 0 := by
    have h := congrArg (fun q : LinearMap.ker π ↦ q.val.val i) eq
    change b*v.val.val i = coord x - coord y at h
    rwa [equal,sub_self] at h
  have zero : b = 0 := (mul_eq_zero.mp bi).resolve_right ni
  have vanish : (0 : LinearMap.ker π) = w := by simpa only [zero,zero_smul] using eq
  have same : Fin.snoc (α := fun _ ↦ K) x 1 = Fin.snoc y 1 :=
    sub_eq_zero.mp (congrArg (fun q : LinearMap.ker π ↦ q.val.val) vanish.symm)
  funext j; simpa only [Fin.snoc_castSucc] using congrFun same j.castSucc

/-- Projection onto one affine coordinate is injective on a line meeting
this chart. Any rank-two subspace of the cone is allowed. -/
theorem affineLine_box (U : Submodule K (Vec K (n+1))) (rank : finrank K U = 2) (B : ℝ) (hB : 1 ≤ B) :
    CardBound {x ∈ integralBox K n B | Fin.snoc x 1 ∈ U} ((3:ℝ)^finrank ℚ K * B) := by
  classical
  let S := {x ∈ integralBox K n B | Fin.snoc x 1 ∈ U}
  change CardBound S _
  obtain ⟨i,sep⟩ := affineLine_injectiveCoordinate U rank
  let coord (x : Vec K n) := Fin.snoc (α := fun _ ↦ K) x 1 i
  have inj : Set.InjOn coord S := sep.mono (fun _ hx ↦ hx.2)
  have maps : Set.MapsTo coord S {b : K | integralWidth b B} := by
    intro x hx
    change integralWidth (Fin.snoc (α := fun _ ↦ K) x 1 i) B
    cases i using Fin.lastCases with
    | last => simpa [integralWidth] using (show IsIntegral ℤ (1:K) ∧ 1 ≤ B from ⟨isIntegral_one,hB⟩)
    | cast j => simpa only [Fin.snoc_castSucc] using (show integralWidth (x j) B from ⟨hx.1.1 j,hx.1.2 j⟩)
  have box := integralWidth_card K B hB
  exact ⟨Set.Finite.of_injOn maps inj box.1, (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn coord maps inj box.1)).trans box.2⟩

theorem affineSurfaceLines_box (F : Poly K 4) {A : ℝ} (lines : CardBound (surfaceLines F) A) (B : ℝ) (hB : 1 ≤ B) :
    CardBound {x ∈ integralBox K 3 B | integralChartPoint x ∉ offSurfaceLines F} (A*((3:ℝ)^finrank ℚ K*B)) := by
  classical
  let S (U : surfaceLines F) := {x ∈ integralBox K 3 B | Fin.snoc x 1 ∈ U.val}
  apply cardBound_of_set_cover lines _ S _ (by positivity) (fun U ↦ affineLine_box U.val U.property.1 B hB)
  intro x hx
  have mem := hx.2
  change ¬ ∀ W ∈ surfaceLines F, integralChartPoint x ∉ linearPoints W at mem
  push Not at mem
  obtain ⟨U,hU,point⟩ := mem
  exact ⟨⟨U,hU⟩,hx.1,(integralChartPoint_subspace U x).mp point⟩

end DimensionGrowth
