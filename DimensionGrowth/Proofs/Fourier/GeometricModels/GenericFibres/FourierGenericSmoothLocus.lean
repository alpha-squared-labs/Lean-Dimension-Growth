/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GeometricallyReducedGenericFibre
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.DenseSmoothOpen
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.QuasiFiniteCodimensionOne

/-! The dense relative smooth open for induction on the generic fibre
dimension, after a finite radicial modification and reduction. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- At any geometrically reduced fibre of a flat locally finitely presented
morphism, the relative smooth locus is dense in the topological fibre. -/
theorem dense_relativeSmoothLocus_fiber {X S : Scheme.{0}} (f : X ⟶ S)
    [Flat f] [LocallyOfFinitePresentation f] (s : S)
    (geom : GeometricallyReduced (f.fiberToSpecResidueField s)) :
    Dense (Subtype.val ⁻¹' (f.smoothLocus : Set X) : Set (f ⁻¹' {s})) := by
  let p := f.fiberToSpecResidueField s
  have sq : IsPullback (f.fiberι s) p f (S.fromSpecResidueField s) :=
    IsPullback.of_hasPullback _ _
  have : LocallyOfFinitePresentation p :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback sq inferInstance
  have : IsReduced (f.fiber s) := GeometricallyReduced.geometrically_isReduced
    (𝟙 (Spec (S.residueField s))) (𝟙 (f.fiber s)) p
    (show IsPullback (𝟙 _) p p (𝟙 _) from IsPullback.of_horiz_isIso ⟨by simp⟩)
  obtain ⟨U,dU,smU⟩ := (geometricallyReduced_iff_exists_dense_open_smooth p).mp geom
  have dp : Dense (p.smoothLocus : Set (f.fiber s)) := dU.mono fun z hz ↦ by
    have h := Scheme.Hom.smoothLocus_eq_top_iff.mpr smU
    rw [←Scheme.Hom.preimage_smoothLocus_eq U.ι p] at h
    have : (⟨z,hz⟩ : U) ∈ U.ι ⁻¹ᵁ p.smoothLocus := by rw [h]; trivial
    exact this
  rw [Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq (Or.inl ‹Flat f›)] at dp
  change Dense (f.fiberι s ⁻¹' (f.smoothLocus : Set X)) at dp
  simpa only [Set.preimage_preimage,Function.comp_def,Scheme.Hom.fiberι_fiberHomeo_symm]
    using dp.preimage (f.fiberHomeo s).symm.isOpenMap

/-- A dense source open remains dense on the generic fibre. Each point of
that fibre specializes from a generic point of a source component, and
that generic point is still over the generic point of the base. -/
theorem dense_sourceOpen_genericFiber {X S : Scheme.{0}} [IsLocallyNoetherian X]
    [IrreducibleSpace S] (f : X ⟶ S) (A : X.Opens) (hd : Dense (A : Set X)) :
    Dense (Subtype.val ⁻¹' (A : Set X) : Set (f ⁻¹' {genericPoint S})) := by
  intro z
  obtain ⟨C,hC,inc⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    ({z.val} : Set X) isIrreducible_singleton
  let ξ := genericPoints.ofComponent (⟨C,hC⟩ : irreducibleComponents X)
  have hz : ξ.val ⤳ z.val := (genericPoints.isGenericPoint_ofComponent _).specializes (inc rfl)
  have eq : f ξ.val = genericPoint S := by
    have hs := hz.map f.continuous
    rw [show f z.val = genericPoint S from z.property] at hs
    exact (hs.antisymm (genericPoint_specializes _)).eq
  let y : f ⁻¹' {genericPoint S} := ⟨ξ.val,eq⟩
  have hy : y ∈ Subtype.val ⁻¹' (A : Set X) :=
    scheme_genericPoints_mem_dense_open X A.isOpen hd ξ.property
  have spec : y ⤳ z := Topology.IsInducing.subtypeVal.specializes_iff.mp hz
  exact closure_mono (Set.singleton_subset_iff.mpr hy) (specializes_iff_mem_closure.mp spec)

/-- On a nonempty open of the irreducible base, the finite universal
homeomorphism of Tag 0550 has reduced pullback with a relatively smooth
open dense on the generic fibre. The induced map on the sources is also
a finite universal homeomorphism. The source may be reducible. -/
theorem exists_radicial_reduction_dense_smooth_open {X S : Scheme.{0}} (f : X ⟶ S)
    [IrreducibleSpace S] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (V : S.Opens) (_ : (V : Set S).Nonempty) (S' : Scheme.{0}) (u : S' ⟶ V)
      (_ : IsFinite u) (_ : UniversalHomeomorphism u) (_ : IsIntegral S') (_ : IsAffine S'),
      let P := pullback (u ≫ V.ι) f
      let r := P.nilradical.subschemeι
      let p := r ≫ pullback.fst (u ≫ V.ι) f
      let v : P.nilradical.subscheme ⟶ pullback V.ι f :=
        pullback.lift (p ≫ u) (r ≫ pullback.snd (u ≫ V.ι) f) (by
          dsimp [p]
          rw [Category.assoc,Category.assoc,pullback.condition]
          rfl)
      IsFinite v ∧ UniversalHomeomorphism v ∧ Flat p ∧ FinitePresentation p ∧
        ∃ O : P.nilradical.subscheme.Opens, Smooth (O.ι ≫ p) ∧
          Dense (Subtype.val ⁻¹' (O : Set P.nilradical.subscheme) :
            Set (p ⁻¹' {genericPoint S'})) := by
  obtain ⟨V,ne,S',u,fin,home,int,aff,vfin,vhome,flat,fp,geo⟩ :=
    exists_finiteUniversalHomeomorphism_geometricallyReduced_genericFiber f
  refine ⟨V,ne,S',u,fin,home,int,aff,vfin,vhome,flat,fp,?_⟩
  let P := pullback (u ≫ V.ι) f
  let p := P.nilradical.subschemeι ≫ pullback.fst (u ≫ V.ι) f
  have : LocallyOfFinitePresentation p := fp.1
  have : Flat p := flat
  refine ⟨p.smoothLocus,?_,dense_relativeSmoothLocus_fiber p _ (geo _ (genericPoint_spec S'))⟩
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  rw [←Scheme.Hom.preimage_smoothLocus_eq p.smoothLocus.ι p]
  simp

end DimensionGrowth.Fourier
