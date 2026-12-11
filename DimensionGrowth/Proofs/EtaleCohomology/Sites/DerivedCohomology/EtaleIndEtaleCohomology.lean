/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLimitChartCohomology
public import StacksFrontier.RingTheory.Etale.IndEtaleUniverse

/-! Continuity on the ind-étale algebra of a projected strict-local fibre,
as required in SGA 7 I, Exposé I, 4.2(ii). -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleField
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R A Λ : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing Λ]
local notation "X" => Spec (CommRingCat.of R)
local notation "M" => ModuleCat.{0} Λ
local notation:max "sec" Y:arg => (sheafSections (Scheme.smallEtaleTopology Y) M).obj (op (baseObject Y))

/-- Vanishing on the affine étale charts of Spec R passes to every
ind-étale R-algebra with the original coefficients pulled back to its
spectrum. A presentation of the ind-étale algebra is constructed inside
the proof. -/
theorem indEtaleCohomology_zero (indEt : StacksDraft.IndEtale R A)
    (F : Sheaf (X).smallEtaleTopology M) (q : ℕ)
    (zero : ∀ W : (X).Etale, IsAffine W.left →
      IsZero (((sec W.left).rightDerived q).obj ((arithmeticPullback W.hom M).obj F))) :
    IsZero (((sec (Spec (.of A))).rightDerived q).obj
      ((arithmeticPullback (Spec.algebraMap R A) M).obj F)) := by
  have h := StacksDraft.indEtale_iff.mp indEt
  rw [CommAlgCat.ind_etale_iff_ind_algebraMap, MorphismProperty.ind_iff_ind_underMk] at h
  obtain ⟨J,_,_,P,het⟩ := h
  have : Nonempty Jᵒᵖ := IsCofiltered.nonempty
  let U := Under.forget (CommRingCat.of R)
  let D := (P.diag ⋙ U).op ⋙ Scheme.Spec
  let base : D ⟶ (Functor.const Jᵒᵖ).obj (X) := {
    app j := Spec.map (P.diag.obj j.unop).hom
    naturality := by
      intro i j a
      change Spec.map _ ≫ Spec.map _ = _ ≫ 𝟙 _
      rw [Category.comp_id, ← Spec.map_comp]
      exact congrArg Spec.map (Under.w (P.diag.map a.unop)) }
  let cone := Scheme.Spec.mapCone (U.mapCocone P.cocone).op
  have fac (j : Jᵒᵖ) : cone.π.app j ≫ base.app j = Spec.algebraMap R A := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (Under.w (P.ι.app j.unop))
  let E : Jᵒᵖ ⥤ (X).Etale := MorphismProperty.Comma.lift (Over.lift D base)
    (fun j ↦ (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (het j.unop))
    (fun _ ↦ trivial) (fun _ ↦ trivial)
  let c : Cone (E ⋙ Scheme.Etale.forget (X)) := Over.liftCone D base cone _ fac
  have lim : IsLimit c := Over.isLimitLiftCone D base cone _ fac
    (isLimitOfPreserves Scheme.Spec (isColimitOfPreserves U P.isColimit).op)
  have aff (j : Jᵒᵖ) : IsAffine (E.obj j).left := inferInstanceAs (IsAffine (Spec _))
  exact etaleLimitCohomology_zero E c lim F q (fun i ↦ zero _ (aff i))

end DimensionGrowth.EtaleField
