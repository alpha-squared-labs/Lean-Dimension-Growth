/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines
import Mathlib.Algebra.MvPolynomial.Funext

/-! The contained planes in the cubic threefold count, counted using a single
geometrically integral, nonruled hyperplane section. Each plane cuts
out a line on that surface. A proper polar bounds the number of planes
giving a fixed line, even when the threefold has a point vertex. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]

/-- Every contained ambient codimension-two subspace cuts a line on
an integral cubic surface section. -/
theorem codimTwo_surfaceTrace {d : ℕ} {F : Poly k (d+3)} (hom : F.IsHomogeneous 3)
    (J : Vec k 4 →ₗ[k] Vec k (d+3)) (inj : Function.Injective J)
    (sectionIrred : Irreducible (linearPullback J F))
    {U : Submodule k (Vec k (d+3))} (rank : finrank k U = d+1) (van : ∀ x ∈ U, eval x F = 0) :
    U.comap J ∈ surfaceLines (linearPullback J F) := by
  let H := LinearMap.range J
  let W := U.comap J
  have cut : W.map J = U ⊓ H := (Submodule.map_comap_eq J U).trans (inf_comm ..)
  have dim : finrank k W = finrank k (U ⊓ H : Submodule k (Vec k (d+3))) := by
    rw [← cut]
    exact (Submodule.equivMapOfInjective J inj W).finrank_eq
  have dimH : finrank k H = 4 := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k)
  have dims := Submodule.finrank_sup_add_finrank_inf_eq U H
  have upper : finrank k (U ⊔ H : Submodule k (Vec k (d+3))) ≤ d+3 :=
    (Submodule.finrank_le _).trans_eq (finrank_fin_fun k)
  have onCut (x) (hx : x ∈ W) : eval x (linearPullback J F) = 0 :=
    (eval_linearPullback J x F).trans (van _ hx)
  have cap : finrank k W < 4 := by
    have ne : W ≠ ⊤ := by
      intro all; apply sectionIrred.ne_zero
      exact MvPolynomial.funext fun x ↦ (onCut x (all ▸ Submodule.mem_top)).trans (map_zero _).symm
    exact (Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ne)).trans_le (by rw [finrank_top,finrank_fin_fun])
  have proper : finrank k W ≠ 3 := by
    intro h
    obtain ⟨x,hx,out⟩ := irreducibleCubic_properPlane _ (homogeneous_linearPullback J hom) sectionIrred W h
    exact out (onCut x hx)
  exact ⟨(show finrank k W = 2 by omega), onCut⟩

/-- Six times the uniform line bound of one nonruled cubic surface
bounds all geometric planes in the threefold. -/
theorem threefoldPlanes_of_nonruledSection :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k 5),
      F.IsHomogeneous 3 → Irreducible F → 4 ≤ effective F →
      ∀ J : Vec k 4 →ₗ[k] Vec k 5, Function.Injective J →
        Irreducible (linearPullback J F) → ¬ruled (linearPullback J F) →
        CardBound (sectionPlanes F ⊤) C := by
  obtain ⟨A,hA,lines⟩ := nonruledSurfaceLines_count
  refine ⟨A*6,mul_pos hA (by norm_num),?_⟩
  intro k _ _ _ F hom irr rank J inj sectionIrred nonruled
  let G := linearPullback J F
  let parents (W : surfaceLines G) := {U ∈ sectionPlanes F ⊤ | W.val.map J ≤ U}
  refine cardBound_of_set_cover (lines k G (homogeneous_linearPullback J hom) sectionIrred nonruled)
    _ parents ?_ (by norm_num : (0 : ℝ) ≤ 6) ?_
  · rintro U hU
    exact ⟨⟨U.comap J, codimTwo_surfaceTrace (d := 2) hom J inj sectionIrred hU.1 hU.2.2⟩,
      hU, Submodule.map_le_iff_le_comap.mpr le_rfl⟩
  · intro W
    have dim : finrank k (W.val.map J) = 2 :=
      (Submodule.equivMapOfInjective J inj W.val).finrank_eq.symm.trans W.property.1
    obtain ⟨w,hw,nz⟩ := exists_nonvertex_in_subspace (F := F) (W.val.map J) (by omega)
    obtain ⟨fin,bound⟩ := cubicLinearSpaces_through_nonvertex (d := 2) hom irr w nz
    have sub : parents W ⊆ {U : Submodule k (Vec k 5) | finrank k U = 3 ∧ w ∈ U ∧ ∀ x ∈ U, eval x F = 0} :=
      fun U h ↦ ⟨h.1.1,h.2 hw,h.1.2.2⟩
    exact ⟨fin.subset sub, by exact_mod_cast (Set.ncard_le_ncard sub fin).trans bound⟩

/-- The height bound counts original rational points even on planes
that only exist over the algebraic closure. -/
theorem threefoldPlanePoints_of_nonruledSection (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) 5), F.IsHomogeneous 3 → Irreducible F → 4 ≤ effective F →
      ∀ J : Vec (Alg K) 4 →ₗ[Alg K] Vec (Alg K) 5, Function.Injective J →
        Irreducible (linearPullback J F) → ¬ruled (linearPullback J F) → ∀ B : ℝ, 1 ≤ B →
        CardBound (atHeight {p : Point K 5 | ∃ U ∈ sectionPlanes F ⊤, extendVec (algebraMap K (Alg K)) p.rep ∈ U} B)
          (C*B^3) := by
  obtain ⟨A,hA,planes⟩ := threefoldPlanes_of_nonruledSection
  obtain ⟨D,hD,points⟩ := geometricLinearSpace_height_count K
  refine ⟨A*D^3,mul_pos hA (pow_pos (zero_lt_one.trans_le hD) _),?_⟩
  intro F hom irr rank J inj sectionIrred nonruled B hB
  let T (U : sectionPlanes F ⊤) := atHeight {p : Point K 5 | extendVec (algebraMap K (Alg K)) p.rep ∈ U.val} B
  rw [mul_assoc,← mul_pow]
  refine cardBound_of_set_cover (planes (Alg K) F hom irr rank J inj sectionIrred nonruled) _ T ?_ (by positivity) ?_
  · rintro p ⟨⟨U,hU,hp⟩,height⟩
    exact ⟨⟨U,hU⟩,hp,height⟩
  · intro U
    simpa only [U.property.1] using points 5 (Alg K) U.val B hB

end DimensionGrowth
