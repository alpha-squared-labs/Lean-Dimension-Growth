/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.AlgebraicGeometry.RationalPoint.Image
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation
public import TauCeti.Topology.Constructible.Basic
public import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! A subgroup containing every geometric point of a nonempty Zariski open
in an irreducible algebraic group is the full group of points. Applied to a
dominant power map, this produces roots over the algebraically closed base. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

namespace DimensionGrowth.GeometricGroup

universe u
/-- Injectivity on one local ring forces dominance when the target is irreducible:
the prime spectrum of each target stalk contains its generic point. -/
theorem dominant_of_injective_stalkMap {X Y : Scheme.{u}} [IrreducibleSpace Y]
    (f : X ⟶ Y) (x : X) (inj : Function.Injective (f.stalkMap x)) : IsDominant f := by
  have hd : IsDominant (Y.fromSpecStalk (f x)) := by
    constructor
    change Dense (Set.range _)
    rw [Scheme.range_fromSpecStalk, dense_iff_closure_eq, ← Set.univ_subset_iff]
    rw [← (genericPoint_spec Y).def]
    apply closure_mono
    exact Set.singleton_subset_iff.mpr ((genericPoint_spec Y).specializes trivial)
  have he : IsDominant (Spec.map (f.stalkMap x)) := by
    constructor
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    rw [(RingHom.injective_iff_ker_eq_bot _).mp inj]
    exact bot_le
  have : IsDominant (X.fromSpecStalk x ≫ f) := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk]
    infer_instance
  exact IsDominant.of_comp (X.fromSpecStalk x) f

variable {k : Type u} [Field k] [IsAlgClosed k]
variable (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [LocallyOfFiniteType G.hom] [IrreducibleSpace G.left]

/-- Points with values in the base field, with the group law induced by the group object. -/
abbrev Points (G : Over (Spec (CommRingCat.of k))) := (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G)

/-- Two translates of a nonempty open meet in a rational point. Consequently
its rational points generate the whole group, even for noncommutative groups. -/
theorem subgroup_eq_top_of_open (H : Subgroup (Points G)) (U : G.left.Opens) (ne : (U : Set G.left).Nonempty)
    (inH : ∀ p : Points G, p.left (IsLocalRing.closedPoint k) ∈ U → p ∈ H) : H = ⊤ := by
  apply top_unique
  intro q _
  let t : G.left ≅ G.left := (Over.forget (Spec (CommRingCat.of k))).mapIso (TauCeti.leftTranslation q)
  have ht : Set.Nonempty (t.hom ⁻¹' (U : Set G.left)) := ne.preimage t.hom.homeomorph.surjective
  have op := U.isOpen.preimage t.hom.continuous
  have inter : ((U : Set G.left) ∩ (t.hom ⁻¹' (U : Set G.left))).Nonempty :=
    (op.dense ht).inter_open_nonempty _ U.isOpen ne
  obtain ⟨a,ha,hin⟩ := (U.isOpen.inter op).isLocallyClosed.exists_rationalPoint_mem G.hom inter
  let b : Points G := Over.homMk a ha
  have hb : b ∈ H := inH b hin.1
  have hqb : q*b ∈ H := by
    apply inH
    have he : b ≫ (TauCeti.leftTranslation q).hom = q*b := by
      rw [TauCeti.comp_leftTranslation_hom]
      simp
    rw [← he]
    exact hin.2
  simpa using H.mul_mem hqb (H.inv_mem hb)

variable [IsCommMonObj G]

/-- The `n`-th power on valued points is induced by this endomorphism. -/
abbrev powerMorphism (n : ℕ) : G ⟶ G := (𝟙 G) ^ n

/-- For an irreducible finite-type group, dominance of the power map suffices
for surjectivity on rational points. Chevalley gives a dense open in its
image, and rational points lift along a finite-type morphism. -/
theorem power_points_surjective_of_dominant (n : ℕ)
    [LocallyOfFinitePresentation (powerMorphism G n).left] [QuasiCompact (powerMorphism G n).left]
    [CompactSpace G.left] [QuasiSeparatedSpace G.left] [IsDominant (powerMorphism G n).left] :
    Function.Surjective (fun p : Points G ↦ p ^ n) := by
  let f := powerMorphism G n
  let H := (powMonoidHom (α := Points G) n).range
  have constr : Topology.IsConstructible (Set.range f.left) := by
    simpa using f.left.isConstructible_image Topology.IsConstructible.univ
  let U : G.left.Opens := ⟨interior (Set.range f.left), isOpen_interior⟩
  have ne := (constr.dense_interior f.left.denseRange).nonempty
  have full := subgroup_eq_top_of_open G H U ne (fun p hp ↦ by
    obtain ⟨q,hq⟩ := (f.left.exists_comp_eq_iff_mem_range p.left).mpr (interior_subset hp)
    let b : Points G := Over.homMk q (by
      rw [← Over.w f, ← Category.assoc, hq]
      exact Over.w p)
    refine ⟨b,?_⟩
    change b^n = p
    have e : b ≫ f = p := Over.OverMorphism.ext hq
    simpa [f, powerMorphism, MonObj.comp_pow] using e)
  intro p
  have h : p ∈ H := full ▸ trivial
  exact h

end DimensionGrowth.GeometricGroup
