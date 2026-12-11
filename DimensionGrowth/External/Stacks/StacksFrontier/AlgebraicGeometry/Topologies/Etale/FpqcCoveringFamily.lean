/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.JointlySurjectiveSieves
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Limits
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Precoverage

/-! A covering family of the final object of the small étale site is an fpqc covering family
of the underlying scheme. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Covering sieves of the small étale site are jointly surjective -/

/-! ### The structure morphisms of a covering family of the final object -/

/-- The unique morphism from an object of `S_étale` to the final object `S / S` is, on underlying
schemes, the structure morphism of that object. -/
public theorem toScheme_map_from_final (X : SmallEtale B S hS) :
    (toScheme B S hS).map ((finalIsTerminal B S hS).from X) = B.inclusion.map X.obj.hom := by
  have h : (finalIsTerminal B S hS).from X =
      ObjectProperty.homMk (P := BigEtaleOver.IsEtaleOver B S hS)
        (Over.homMk (U := X.obj) (V := Over.mk (𝟙 (B.obj S hS))) X.obj.hom (by simp)) :=
    (finalIsTerminal B S hS).hom_ext _ _
  rw [h]
  rfl

/-- **A family of objects of the small étale site of `S`, read as a family of schemes over
`S`.**  Its members are the underlying schemes and its morphisms the structure morphisms; this
is the shape in which `AlgebraicGeometry.QuasicoherentDescentData` and the effectivity half of
Stacks 023T consume a covering family. -/
public def coveringHypercover {I : Type w} (X : I → SmallEtale B S hS) :
    PreZeroHypercover.{w} S where
  I₀ := I
  X i := (toScheme B S hS).obj (X i)
  f i := B.inclusion.map (X i).obj.hom

/-- **The structure morphisms of a covering family of the final object of `S_étale` are jointly
surjective on the points of `S`.**

Every arrow of the sieve `Sieve.ofObjects X` at the final object factors through some member
`X i`, uniquely so, the target being final; so the image of such an arrow is contained in the
image of the structure morphism of `X i`, and the arrows are jointly surjective by
`AlgebraicGeometry.SmallEtale.exists_mem_arrows_mem_range`. -/
public theorem exists_mem_range_structureMorphism_of_coversTop {I : Type w}
    (X : I → SmallEtale B S hS) (hX : (topology B S hS).CoversTop X)
    (x : (toScheme B S hS).obj (final B S hS)) :
    ∃ i, x ∈ Set.range (B.inclusion.map (X i).obj.hom) := by
  obtain ⟨W, g, ⟨i, ⟨h⟩⟩, y, hy⟩ :=
    exists_mem_arrows_mem_range B S hS (hX (final B S hS)) x
  refine ⟨i, ?_⟩
  have hg : g = h ≫ (finalIsTerminal B S hS).from (X i) :=
    (finalIsTerminal B S hS).hom_ext _ _
  refine ⟨(toScheme B S hS).map h y, ?_⟩
  rw [← hy, hg, Functor.map_comp, ← toScheme_map_from_final B S hS (X i)]
  rfl

/-- The members of `AlgebraicGeometry.SmallEtale.coveringHypercover` are flat: they are the
structure morphisms of objects of the small étale site, which are étale. -/
public instance flat_coveringHypercover_f {I : Type w} (X : I → SmallEtale B S hS) (i : I) :
    Flat ((coveringHypercover B S hS X).f i) :=
  inferInstanceAs (Flat (B.inclusion.map (X i).obj.hom))

/-- The members of `AlgebraicGeometry.SmallEtale.coveringHypercover` are locally of finite
presentation, being étale. -/
public instance locallyOfFinitePresentation_coveringHypercover_f {I : Type w}
    (X : I → SmallEtale B S hS) (i : I) :
    LocallyOfFinitePresentation ((coveringHypercover B S hS X).f i) :=
  inferInstanceAs (LocallyOfFinitePresentation (B.inclusion.map (X i).obj.hom))

/-! ### The family is an fppf, hence an fpqc, covering family -/

/-- **A covering family of the final object of `S_étale` is an fppf covering family of `S`.**
The structure morphisms are étale, hence flat and locally of finite presentation, and they are
jointly surjective. -/
public theorem presieve₀_mem_fppfPrecoverage_coveringHypercover {I : Type w}
    (X : I → SmallEtale B S hS) (hX : (topology B S hS).CoversTop X) :
    (coveringHypercover B S hS X).presieve₀ ∈ Scheme.fppfPrecoverage.{u} S :=
  (Scheme.ofArrows_mem_precoverage_iff (P := @Flat ⊓ @LocallyOfFinitePresentation)).mpr
    ⟨exists_mem_range_structureMorphism_of_coversTop B S hS X hX,
      fun i ↦ ⟨flat_coveringHypercover_f B S hS X i,
        locallyOfFinitePresentation_coveringHypercover_f B S hS X i⟩⟩

/-- **A covering family of the final object of `S_étale` is an fpqc covering family of `S`.**
An fppf covering family is an fpqc covering family, flat morphisms locally of finite
presentation being open. -/
public theorem presieve₀_mem_fpqcPrecoverage_coveringHypercover {I : Type w}
    (X : I → SmallEtale B S hS) (hX : (topology B S hS).CoversTop X) :
    (coveringHypercover B S hS X).presieve₀ ∈ Scheme.fpqcPrecoverage.{u} S :=
  Scheme.fppfPrecoverage_le_fpqcPrecoverage _
    (presieve₀_mem_fppfPrecoverage_coveringHypercover B S hS X hX)

end AlgebraicGeometry.SmallEtale

end
