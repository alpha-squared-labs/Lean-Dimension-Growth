/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteFreeRefinement
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleComponentFiniteFreeCharts
public import Mathlib.LinearAlgebra.TensorProduct.Free

/-! The affine étale refinement of a finite free map persists on every affine test
scheme over either polynomial chart of an actual compactified component. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A single affine étale surjection of the base whose pullback factors through
the specified cover of the source. -/
def AffineEtaleCoverRefinement {X Y T : Scheme.{0}} (f : Y ⟶ X) (u : T ⟶ Y) : Prop :=
  ∃ (D : CommRingCat.{0}) (g : Spec D ⟶ X), Etale g ∧ Function.Surjective g ∧
    ∃ l : pullback f g ⟶ T, l ≫ u = pullback.fst _ _

theorem affineEtaleCoverRefinement_of_iso {X Y Y' T : Scheme.{0}} (f : Y ⟶ X) (u : T ⟶ Y)
    (f' : Y' ⟶ X) (e : Y ≅ Y') (w : e.hom ≫ f' = f)
    (r : AffineEtaleCoverRefinement f' (u ≫ e.hom)) : AffineEtaleCoverRefinement f u := by
  obtain ⟨D,g,hg,surj,l,hl⟩ := r
  let a : pullback f g ⟶ pullback f' g := pullback.lift (pullback.fst f g ≫ e.hom) (pullback.snd f g)
    (by rw [Category.assoc,w,pullback.condition])
  refine ⟨D,g,hg,surj,a ≫ l,(cancel_mono e.hom).mp ?_⟩
  rw [Category.assoc,Category.assoc,hl]
  exact pullback.lift_fst ..

/-- For any affine base change of a finite free affine morphism, in any presentation
of the cartesian square, the upstairs cover has a downstairs affine étale refinement. -/
theorem finiteFreeCartesianEtaleSurjection_refinement (A B E : CommRingCat.{0}) [Algebra A B]
    [Module.Finite A B] [Module.Free A B] {Y T : Scheme.{0}} (q : Y ⟶ Spec B) (v : Y ⟶ Spec E)
    (a : Spec E ⟶ Spec A) (sq : IsPullback q v (Spec.algebraMap A B) a)
    (u : T ⟶ Y) [Etale u] (cover : Function.Surjective u) : AffineEtaleCoverRefinement v u := by
  let : Algebra A E := (Spec.preimage a).hom.toAlgebra
  let B' := E ⊗[A] B
  let i : Spec (.of B') ⟶ Spec B := Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
  let v' := Spec.algebraMap E B'
  have sq' : IsPullback v' i a (Spec.algebraMap A B) := by
    have h := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A E B)
    have ea : Spec.algebraMap A E = a := Spec.map_preimage a
    rw [← ea]
    exact h
  let e := sq.flip.isoIsPullback _ _ sq'
  apply affineEtaleCoverRefinement_of_iso v u v' e (sq.flip.isoIsPullback_hom_fst _ _ sq')
  have surj : Function.Surjective e.hom := fun x ↦ ⟨e.inv x,congrArg (fun h ↦ h x) e.inv_hom_id⟩
  exact finiteFreeEtaleSurjection_refinement E (.of B') (u ≫ e.hom) (surj.comp cover)

/-- Sections finite free for the chart morphism suffice on every affine test scheme. -/
theorem finiteFreeAffineChartEtaleSurjection_refinement {X Y T : Scheme.{0}} (A E : CommRingCat.{0})
    (f : X ⟶ Spec A) [IsAffine X]
    (free : letI := ((Scheme.ΓSpecIso A).inv ≫ f.appTop).hom.toAlgebra
            Module.Finite A Γ(X,⊤) ∧ Module.Free A Γ(X,⊤))
    (q : Y ⟶ X) (v : Y ⟶ Spec E) (a : Spec E ⟶ Spec A) (sq : IsPullback q v f a)
    (u : T ⟶ Y) [Etale u] (cover : Function.Surjective u) : AffineEtaleCoverRefinement v u := by
  let b := (Scheme.ΓSpecIso A).inv ≫ f.appTop
  let : Algebra A Γ(X,⊤) := b.hom.toAlgebra
  have : Module.Finite A Γ(X,⊤) := free.1
  have : Module.Free A Γ(X,⊤) := free.2
  have w : X.isoSpec.hom ≫ Spec.algebraMap A Γ(X,⊤) = f := by
    change X.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso A).inv ≫ f.appTop) = f
    rw [Spec.map_comp, Scheme.isoSpec_hom_naturality_assoc, Scheme.isoSpec_Spec_hom]
    simp
  have box : IsPullback X.isoSpec.hom f (Spec.algebraMap A Γ(X,⊤)) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [w,Category.comp_id]⟩
  have outer : IsPullback (q ≫ X.isoSpec.hom) v (Spec.algebraMap A Γ(X,⊤)) a := by
    simpa only [Category.comp_id] using sq.paste_horiz box
  exact finiteFreeCartesianEtaleSurjection_refinement A Γ(X,⊤) E _ v a outer u cover

/-- If the original morphism has a finite free affine chart, any affine test map
factoring through that chart has the same refinement property for the actual pullback. -/
theorem finiteFreeEtaleSurjection_refinement_onChart {S X Y T : Scheme.{0}} (A E : CommRingCat.{0})
    (f : X ⟶ S) [IsFinite f] (c : Spec A ⟶ S)
    (free : letI := ((Scheme.ΓSpecIso A).inv ≫ (pullback.snd f c).appTop).hom.toAlgebra
            Module.Finite A Γ(pullback f c,⊤) ∧ Module.Free A Γ(pullback f c,⊤))
    (q : Y ⟶ X) (v : Y ⟶ Spec E) (a : Spec E ⟶ Spec A) (sq : IsPullback q v f (a ≫ c))
    (u : T ⟶ Y) [Etale u] (cover : Function.Surjective u) : AffineEtaleCoverRefinement v u := by
  have : IsAffine (pullback f c) := isAffine_of_isAffineHom (pullback.snd f c)
  exact finiteFreeAffineChartEtaleSurjection_refinement A E (pullback.snd f c) free _ v a
    (sq.of_right' (IsPullback.of_hasPullback f c)) u cover

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "c" => parameterCompactification κ (fixedSquareDiscriminant (inc m) (inc d) (inc e))
local notation "π" i:arg => (modTwoProductComponentMap m d e i ≫ (c).j).fromNormalization

/-- On either polynomial chart of the projective parameter line, any surjective étale
cover of the base change of the actual compactified component admits an étale base refinement. -/
theorem modTwoProductComponent_chartEtaleRefinement (i : (modTwoProductCurveComponents m d e).ι) (b : Bool)
    (E : CommRingCat.{0}) (a : Spec E ⟶ Spec (.of (Polynomial κ))) {Y T : Scheme.{0}}
    (q : Y ⟶ _) (v : Y ⟶ Spec E) (sq : IsPullback q v (π i) (a ≫ ParameterProjectiveLine.polynomialChart κ b))
    (u : T ⟶ Y) [Etale u] (cover : Function.Surjective u) : AffineEtaleCoverRefinement v u := by
  have : IsFinite (π i) := modTwoProductComponent_normalization_finite m d e i
  exact finiteFreeEtaleSurjection_refinement_onChart (.of (Polynomial κ)) E (π i)
    (ParameterProjectiveLine.polynomialChart κ b) (modTwoProductComponent_chartFiniteFree m d e i b)
    q v a sq u cover

end DimensionGrowth.FixedSquareEllipticOpen
