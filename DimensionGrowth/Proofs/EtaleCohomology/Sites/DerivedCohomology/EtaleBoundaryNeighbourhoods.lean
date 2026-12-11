/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Sites.Whiskering

/-! Étale neighbourhoods of vanishing of a section and their intersections
on a preirreducible scheme. -/

@[expose] public noncomputable section

universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace DimensionGrowth.EtaleCompactSections

variable {S : Scheme.{u}} {R : Type u} [Ring R]

abbrev baseObject (S : Scheme.{u}) : S.Etale := Scheme.Etale.mk (𝟙 S)

def toBase (V : S.Etale) : V ⟶ baseObject S :=
  MorphismProperty.Over.homMk V.hom (Category.comp_id _)

theorem eq_toBase {V : S.Etale} (f : V ⟶ baseObject S) : f = toBase V := by
  apply (Scheme.Etale.forget S ⋙ Over.forget S).map_injective
  exact (Category.comp_id _).symm.trans (Over.w ((Scheme.Etale.forget S).map f))

/-- A geometric point at every topological point, using its separably
closed residue field. -/
def geometricPoint (x : S) : Spec (.of (SeparableClosure (S.residueField x))) ⟶ S :=
  (Scheme.SpecToEquivOfField (SeparableClosure (S.residueField x)) S).symm
    ⟨x, CommRingCat.ofHom (algebraMap (S.residueField x) _)⟩

@[simp] theorem geometricPoint_image (x : S) : geometricPoint x default = x := by
  simp [geometricPoint, Scheme.SpecToEquivOfField]

/-- A section vanishing in the geometric stalk actually vanishes on an
étale neighbourhood of the underlying point. The image is kept explicitly. -/
theorem exists_zero_neighbourhood
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} R))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ S)
    (hz : IsZero ((Scheme.pointSmallEtale p).sheafFiber.obj F))
    (s : F.obj.obj (op (baseObject S))) :
    ∃ (V : S.Etale) (v : V.left), V.hom v = p default ∧ F.obj.map (toBase V).op s = 0 := by
  let Φ := Scheme.pointSmallEtale p
  let b : Φ.fiber.obj (baseObject S) := Over.homMk p (Category.comp_id _)
  have hi := ModuleCat.subsingleton_of_isZero hz
  obtain ⟨V,f,v,-,hf⟩ := (Φ.toPresheafFiber_eq_iff' (baseObject S) b s 0).mp (hi.elim _ _)
  let y := Scheme.pointSmallEtaleFiberObjToPreimage p rfl v
  have he : f = toBase V := eq_toBase f
  exact ⟨V,y.1,y.2,by simpa [he] using hf⟩

/-- Two nonempty étale neighbourhoods of a preirreducible scheme have a
nonempty scheme-theoretic fibre product. -/
theorem nonempty_fiberProduct [PreirreducibleSpace S] {V W : Scheme.{u}}
    (a : V ⟶ S) (b : W ⟶ S) [Etale a] [Etale b] [Nonempty V] [Nonempty W] :
    Nonempty (pullback a b).carrier := by
  obtain ⟨_,ha,w,rfl⟩ := nonempty_preirreducible_inter a.isOpenMap.isOpen_range b.isOpenMap.isOpen_range
    (Set.range_nonempty a) (Set.range_nonempty b)
  have hw : w ∈ Set.range (pullback.snd a b) := by
    rw [Scheme.Pullback.range_snd]
    exact ha
  exact ⟨hw.choose⟩

end DimensionGrowth.EtaleCompactSections
