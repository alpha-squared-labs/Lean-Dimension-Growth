/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomStalk
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-! Over the binary field a local system of rank one has a unique global
orientation.  This removes the choice of a relative trace class for a binary
top direct image once its local constancy and geometric fibres are known. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Local isomorphisms to an object with rigid restrictions glue uniquely.
The cover-dense subcategory of trivializing objects suffices. -/
def fourierLocalSystemIso {C A : Type*} [Category* C] [Category* A]
    (J : GrothendieckTopology C) (F G : Sheaf J A)
    (triv : ObjectProperty C := fun U ↦ Nonempty (F.over U ≅ G.over U))
    [dense : triv.ι.IsCoverDense J] (frame : ∀ U : triv.FullSubcategory, F.over U.obj ≅ G.over U.obj)
    (unique : ∀ (U : C) (a b : F.over U ≅ G.over U), a.hom = b.hom) : F ≅ G := by
  let I := triv.ι
  apply Functor.IsCoverDense.sheafIso (G := I)
  refine NatIso.ofComponents (F := I.op ⋙ F.obj) (G := I.op ⋙ G.obj) (fun U : triv.FullSubcategoryᵒᵖ ↦ ((sheafToPresheaf _ _).mapIso (frame U.unop)).app
    (op (Over.mk (𝟙 U.unop.obj)))) ?_
  intro U V v
  let g := I.map v.unop
  let h : (Over.map g).obj (Over.mk (𝟙 V.unop.obj)) ⟶ Over.mk (𝟙 U.unop.obj) := Over.homMk g (by simp)
  have a := (frame U.unop).hom.hom.naturality h.op
  have t := congrArg (fun (m : F.over V.unop.obj ⟶ G.over V.unop.obj) ↦
    m.hom.app (op (Over.mk (𝟙 V.unop.obj))))
    (unique V.unop.obj (Sheaf.overIsoRestrict (frame U.unop) g) (frame V.unop))
  simp only [Sheaf.overIsoRestrict_hom_hom_app] at t
  exact (congrArg (fun k : F.obj.obj (op V.unop.obj) ⟶ G.obj.obj (op V.unop.obj) ↦
    F.obj.map g.op ≫ k) t.symm).trans a

private theorem binaryModuleIso_unique {E B : ModuleCat.{0} (ZMod 2)}
    (r : B ≅ ModuleCat.of (ZMod 2) (ZMod 2)) (a b : E ≅ B) : a.hom = b.hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (ConcreteCategory.bijective_of_isIso r.hom).injective
  have test (c : E ≅ B) : r.hom (c.hom x) = 0 ↔ x = 0 := by
    change (c ≪≫ r).hom x = 0 ↔ x = 0
    exact (c ≪≫ r).toLinearEquiv.map_eq_zero_iff
  exact (show ∀ p q : ZMod 2, (p=0 ↔ q=0) → p=q by decide) _ _ ((test a).trans (test b).symm)

variable {S : Scheme.{0}}
local notation "J" => S.smallEtaleTopology
local notation "M" => ModuleCat.{0} (ZMod 2)
local notation "B" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "L" => (constantSheaf (J) M).obj B

attribute [local instance] ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify
  ArtinSchreierTwist.sliceLocallyBijective

/-- On every étale slice the constant binary module has no nonidentity
automorphisms, including slices over disconnected schemes. -/
theorem fourierBinarySliceIso_unique (F : Sheaf (J) M) (U : S.Etale)
    (a b : F.over U ≅ (L).over U) : a.hom = b.hom := by
  let h := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).over U
  apply (h.jointlyFaithful M).map_injective
  rintro ⟨_,⟨⟨P,y⟩⟩⟩
  let Ψ := P.obj.over y
  let r := P.obj.sheafFiberOverIso y (L) ≪≫ P.obj.sheafFiberConstantSheafIso B
  exact binaryModuleIso_unique r (Ψ.sheafFiber.mapIso a) (Ψ.sheafFiber.mapIso b)

/-- Every rank-one binary étale local system is constant. -/
def fourierBinaryLocallyConstantIso (F : Sheaf (J) M)
    (rank : F.IsLocallyConstantIn (J) (fun A ↦ Nonempty (A ≅ B))) : F ≅ L := by
  let P : ObjectProperty S.Etale := fun U ↦ Nonempty (F.over U ≅ (L).over U)
  have : P.ι.IsCoverDense (J) := ⟨fun U ↦ by
    refine (J).superset_covering ?_ ((F.isLocallyConstantIn_iff _).mp rank U)
    intro V f hf
    obtain ⟨A,⟨m⟩,⟨i⟩⟩ := (F.locallyConstantSieve_apply _ f).mp hf
    let e := i ≪≫ ((J).overPullback M V).mapIso ((constantSheaf (J) M).mapIso m)
    exact Presieve.in_coverByImage P.ι (Y := ⟨V,⟨e⟩⟩) f⟩
  exact fourierLocalSystemIso (J) F L P (fun U ↦ U.property.some) (fourierBinarySliceIso_unique F)

/-- Local constancy and the rank measured on the geometric stalks already
give the orientation.  No compatible system of local generators is required. -/
def fourierBinaryOrientationOfStalks (F : Sheaf (J) M) {P : ObjectProperty M}
    (loc : F.IsLocallyConstantIn (J) P)
    (stalk : ∀ x : S, Nonempty ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj F ≅ B)) : F ≅ L := by
  apply fourierBinaryLocallyConstantIso
  let T := baseObject S
  have hT : IsTerminal T := IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ f ↦ eq_toBase f)
  apply (F.isLocallyConstantIn_iff_of_isTerminal _ hT).mpr
  apply (covering_iff _).mpr
  intro x
  let p := geometricPoint (S := S) x
  let Φ := Scheme.pointSmallEtale p
  let y : Φ.fiber.obj T := Over.homMk p (Category.comp_id _)
  obtain ⟨U,f,hf,u,_⟩ := Φ.jointly_surjective _ ((F.isLocallyConstantIn_iff P).mp loc T) y
  obtain ⟨A,_,⟨e⟩⟩ := (F.locallyConstantSieve_apply P f).mp hf
  let v := Scheme.pointSmallEtaleFiberObjToPreimage p rfl u
  let m := EtaleLinearHom.frameGermIso F Φ u e ≪≫ (stalk x).some
  refine ⟨U,toBase U,v.1,(F.locallyConstantSieve_apply _ _).mpr ?_,v.2.trans (geometricPoint_image x)⟩
  exact ⟨A,⟨m⟩,⟨e⟩⟩

end DimensionGrowth
