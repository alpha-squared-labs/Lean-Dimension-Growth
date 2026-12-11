/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFinitePushforwardExact
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteFreeChartRefinement

/-! Finite direct images on the actual component normalizations, and
compact Shapiro on their original discriminant opens. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Y X : Scheme.{0}} (f : Y ⟶ X)
local notation "bc" => etaleBaseChange f

/-- Translate a scheme-theoretic affine refinement into a lift in the
small étale site, with its map to the original covering object. -/
theorem etaleCoverLiftsAt_of_refinement (W : X.Etale)
    (refineCover : ∀ (T : Y.Etale) (p : T ⟶ (bc).obj W), IsAffine T.left → Function.Surjective p.left →
      AffineEtaleCoverRefinement (pullback.fst W.hom f) p.left) (w : W.left) : EtaleCoverLiftsAt f W w := by
  intro T p aff cover
  obtain ⟨D,g,et,sur,l,hl⟩ := refineCover T p aff cover
  let N := Scheme.Etale.mk (g ≫ W.hom)
  let u : N ⟶ W := MorphismProperty.Over.homMk g rfl
  let a := (bc).map u
  let b : ((bc).obj N).left ⟶ pullback (pullback.fst W.hom f) g :=
    pullback.lift a.left (pullback.fst N.hom f) (pullback.lift_fst ..)
  have fac : (b ≫ l) ≫ p.left = a.left := by rw [Category.assoc,hl]; exact pullback.lift_fst ..
  let t : (bc).obj N ⟶ T := MorphismProperty.Over.homMk (b ≫ l) (by
    rw [← MorphismProperty.Over.w p,← Category.assoc,fac]
    exact MorphismProperty.Over.w a)
  exact ⟨N,u,sur w,t,MorphismProperty.Over.Hom.ext fac⟩

/-- An affine cover with finite free coordinate algebras suffices for
the covering criterion throughout the small étale site of the base. -/
theorem finiteFreeCharts_coverLiftNeighborhoods [IsFinite f] {I : Type} (A : I → CommRingCat.{0})
    (c : ∀ i, Spec (A i) ⟶ X) [∀ i, IsOpenImmersion (c i)]
    (cover : ∀ x : X, ∃ i, x ∈ Set.range (c i))
    (free : ∀ i, let g := pullback.snd f (c i)
      letI := ((Scheme.ΓSpecIso (A i)).inv ≫ g.appTop).hom.toAlgebra
      Module.Finite (A i) Γ(pullback f (c i),⊤) ∧ Module.Free (A i) Γ(pullback f (c i),⊤)) :
    HasEtaleCoverLiftNeighborhoods f := by
  intro W w
  obtain ⟨i,hi⟩ := cover (W.hom w)
  let O := W.hom ⁻¹ᵁ (c i).opensRange
  obtain ⟨_,⟨U,hU,rfl⟩,hw,sub⟩ := W.left.isBasis_affineOpens.exists_subset_of_mem_open (show w ∈ O from hi) O.isOpen
  let E := Γ(W.left,U)
  let B := Scheme.Etale.mk (hU.fromSpec ≫ W.hom)
  let b : B ⟶ W := MorphismProperty.Over.homMk hU.fromSpec rfl
  obtain ⟨z,hz⟩ := hU.range_fromSpec.symm.subset hw
  refine ⟨B,b,z,hz,inferInstanceAs (IsAffine (Spec E)),etaleCoverLiftsAt_of_refinement f B ?_ z⟩
  intro T p _ surj
  have inside : Set.range B.hom ⊆ Set.range (c i) := by
    rintro _ ⟨t,rfl⟩
    exact sub (hU.range_fromSpec.subset ⟨t,rfl⟩)
  let a := IsOpenImmersion.lift (c i) B.hom inside
  have square : IsPullback (pullback.snd B.hom f) (pullback.fst B.hom f) f (a ≫ c i) := by
    rw [IsOpenImmersion.lift_fac]
    exact (IsPullback.of_hasPullback B.hom f).flip
  exact finiteFreeEtaleSurjection_refinement_onChart (A i) E f (c i) (free i)
    (pullback.snd B.hom f) (pullback.fst B.hom f) a square p.left surj

variable {V U C : Scheme.{0}} (h : V ⟶ U) [IsFinite h] (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j]
  [IsFinite (h ≫ j).fromNormalization]
attribute [local instance] finiteCoverNormalization_open

/-- Compact Shapiro for the finite normalization of a cover, allowing
ramification on the boundary, in every degree and for arbitrary module coefficients. -/
def normalizationCompactShapiro {R : Type} [CommRing R] (G : Sheaf V.smallEtaleTopology (ModuleCat.{0} R))
    (lift : HasEtaleCoverLiftNeighborhoods (h ≫ j).fromNormalization) (n : ℕ) :
    compactCohomology j ((etaleModuleDirectImage h R).obj G) n ≃+
      compactCohomology (h ≫ j).toNormalization G n := by
  let F := sheafCompose C.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
  let e := F.mapIso (normalizationCoverExtensionByZero h j G)
  exact ((Sheaf.functorH.{0} C.smallEtaleTopology n).mapIso e).addCommGroupIsoToAddEquiv.trans
    (finiteDirectImageCohomology (h ≫ j).fromNormalization lift (compactAbelianSheaf (h ≫ j).toNormalization G) n)

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "c" => parameterCompactification κ (fixedSquareDiscriminant (inc m) (inc d) (inc e))
variable (i : (modTwoProductCurveComponents m d e).ι)
local notation "h" => modTwoProductComponentMap m d e i
local notation "v" => h ≫ (c).j
attribute [local instance] finiteCoverNormalization_open

theorem modTwoProductComponent_coverLiftNeighborhoods : HasEtaleCoverLiftNeighborhoods (v).fromNormalization := by
  have : IsFinite (v).fromNormalization := modTwoProductComponent_normalization_finite m d e i
  let chart (b : Bool) : Spec (.of (Polynomial κ)) ⟶ (c).Xbar := ParameterProjectiveLine.polynomialChart κ b
  let (b : Bool) : IsOpenImmersion (chart b) := inferInstanceAs (IsOpenImmersion (ParameterProjectiveLine.polynomialChart κ b))
  exact finiteFreeCharts_coverLiftNeighborhoods (v).fromNormalization (fun _ : Bool ↦ .of (Polynomial κ)) chart
    (ParameterProjectiveLine.polynomialCharts_cover κ) (modTwoProductComponent_chartFiniteFree m d e i)

/-- For the actual normalized integral component of the pencil cover,
finite pushforward gives compact Shapiro even over the ramified parameters. -/
def modTwoProductComponent_compactShapiro {R : Type} [CommRing R]
    (G : Sheaf ((modTwoProductCurveComponents m d e).opens i).toScheme.smallEtaleTopology (ModuleCat.{0} R)) (n : ℕ) :
    compactCohomology (c).j ((etaleModuleDirectImage (h) R).obj G) n ≃+
      compactCohomology (v).toNormalization G n := by
  have : IsFinite (v).fromNormalization := modTwoProductComponent_normalization_finite m d e i
  exact normalizationCompactShapiro (h) (c).j G (modTwoProductComponent_coverLiftNeighborhoods m d e i) n

end DimensionGrowth.FixedSquareEllipticOpen
