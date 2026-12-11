/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SmallSingularSpaceCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionSecondPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! Within a five-dimensional singular space of a ten-coordinate cubic of effective
rank nine, two different four-dimensional section vertices force the whole space
to preserve one hyperplane section. -/
public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

/-- On the intersection of the direction spaces of two distinct invariant
hyperplanes, every polar is a multiple of the product of their defining forms.
The common directions modulo the cubic vertex have dimension at most one. -/
theorem distinctInvariantSections_intersection (K : Type) [Field K] [NumberField K]
    {n : ℕ} [Nonempty (Fin n)] {F : Poly K n} (hom : F.IsHomogeneous 3)
    {H J E T : Submodule K (Vec K n)} (first : invariantSection F H E)
    (second : invariantSection F J T) (distinct : H ≠ J) :
    finrank K (E ⊓ T : Submodule K _) ≤ finrank K (kernelSpace F) + 1 := by
  let W := E ⊓ T
  obtain ⟨a,na,ker,_⟩ := hyperplane_normal_height H first.1
  obtain ⟨L,factor⟩ := invariantSection_polarFactorMap hom first a na ker
  let R := (dotProductEquiv K (Fin n)).toLinearMap.comp (L.comp (Submodule.inclusion (inf_le_left : W ≤ E)))
  have notSub : ¬J ≤ H := fun inc ↦ distinct (Submodule.eq_of_le_of_finrank_eq inc
    (by have h := first.1; have j := second.1; omega)).symm
  obtain ⟨y,hy,ny⟩ := SetLike.not_le_iff_exists.mp notSub
  have active : a ⬝ᵥ y ≠ 0 := fun zero ↦ ny (ker ▸ (show y ∈ (dotProductEquiv K _ a).ker from zero))
  have image : R.range ≤ J.dualAnnihilator := by
    rintro _ ⟨h,rfl⟩
    apply (J.mem_dualAnnihilator _).mpr
    have prod (x : Vec K n) (hx : x ∈ J) : (a ⬝ᵥ x) * R h x = 0 := by
      have van := invariantSection_polar_vanish second h.property.2 hx
      rw [factor ⟨h.val,h.property.1⟩,map_mul] at van
      change (a ⬝ᵥ x) * (L ⟨h.val,h.property.1⟩ ⬝ᵥ x) = 0
      simpa only [linForm, map_sum, map_mul, eval_C, eval_X, dotProduct] using van
    have zy := (mul_eq_zero.mp (prod y hy)).resolve_left active
    intro x hx
    by_cases hit : a ⬝ᵥ x = 0
    · have plus := prod (x+y) (J.add_mem hx hy)
      rw [dotProduct_add,hit,zero_add,map_add,zy,add_zero] at plus
      exact (mul_eq_zero.mp plus).resolve_left active
    exact (mul_eq_zero.mp (prod x hx)).resolve_left hit
  let includeKer := (W.subtype.comp R.ker.subtype).codRestrict (kernelSpace F) (fun h ↦ by
    apply Submodule.subset_span
    change polar F h.val.val = 0
    rw [factor ⟨h.val.val,h.val.property.1⟩]
    have zero : L ⟨h.val.val,h.val.property.1⟩ = 0 :=
      (dotProductEquiv K (Fin n)).map_eq_zero_iff.mp h.property
    simp [zero,linForm])
  have kerBound := LinearMap.finrank_le_finrank_of_injective (f:=includeKer)
    (fun x y eq ↦ Subtype.ext (Subtype.ext (congrArg (fun z : kernelSpace F ↦ z.val) eq)))
  have rangeBound := Submodule.finrank_mono image
  have dual : finrank K J + finrank K J.dualAnnihilator = n :=
    (Subspace.finrank_add_finrank_dualAnnihilator_eq J).trans (finrank_fin_fun K)
  have cod : finrank K J + 1 = n := second.1
  have one : finrank K J.dualAnnihilator = 1 := Nat.add_left_cancel (dual.trans cod.symm)
  rw [one] at rangeBound
  have total := R.finrank_range_add_finrank_ker
  change finrank K R.range + finrank K R.ker = finrank K W at total
  change finrank K R.ker ≤ finrank K (kernelSpace F) at kerBound
  change finrank K W ≤ _
  omega

/-- Large invariant direction spaces inside the same original singular five-space
are unique unless that entire space acts on a single hyperplane section. -/
theorem singularFiveSpace_largeInvariant_unique (K : Type) [Field K] [NumberField K]
    {F : Poly K 10} (hom : F.IsHomogeneous 3) (eff : effective F=9) (S : Submodule K (Vec K 10))
    (dim : finrank K S=5) (whole : ¬∃ H, invariantSection F H S)
    {E T H J : Submodule K (Vec K 10)} (es : E≤S) (ts : T≤S)
    (largeE : 4≤finrank K E) (largeT : 4≤finrank K T)
    (first : invariantSection F H E) (second : invariantSection F J T) : E=T := by
  by_contra ne
  have span : E ⊔ T = S := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le es ts)
    by_contra! small
    have eqE := Submodule.eq_of_le_of_finrank_le (le_sup_left : E≤E⊔T) (by omega)
    have eqT := Submodule.eq_of_le_of_finrank_le (le_sup_right : T≤E⊔T) (by omega)
    exact ne (eqE.trans eqT.symm)
  by_cases same : H=J
  · subst J
    let V := sectionVertexSpace F H
    have left : E≤V := fun h hh ↦ ⟨first.2.1 hh,fun _ hx ↦ invariantSection_polar_vanish first hh hx⟩
    have right : T≤V := fun h hh ↦ ⟨second.2.1 hh,fun _ hx ↦ invariantSection_polar_vanish second hh hx⟩
    have all : S≤V := span ▸ sup_le left right
    exact whole ⟨H,first.1,fun _ hx ↦ (all hx).1,fun x hx h hh ↦
      (sectionVertex_invariant F H first.1).2.2 x hx h (all hh)⟩
  have vdim : effective F + finrank K (kernelSpace F)=10 := by
    rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq];exact (vertex_kernel_rank F).2
  have inter := distinctInvariantSections_intersection K hom first second same
  have size := Submodule.finrank_sup_add_finrank_inf_eq E T
  rw [span] at size
  omega

end DimensionGrowth
