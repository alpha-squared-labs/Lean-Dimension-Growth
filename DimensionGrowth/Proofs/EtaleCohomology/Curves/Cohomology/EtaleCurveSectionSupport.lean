/-
The codimension argument follows the Tau Ceti contributors,
AlgebraicGeometry/Scheme/GenericPoint/Basic, revision 76161b5b,
copyright 2026, licensed under Apache 2.0.
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtalePunctureLocalization
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
public import TauCeti.Topology.KrullDimension.Basic

/-! A section of an étale abelian sheaf with zero geometric generic stalk
has only finitely many nonzero closed-point germs on each quasi-compact
étale object of a locally Noetherian integral curve. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Scheme.{0}} [IrreducibleSpace C]

/-- In dimension at most one every nongeneric point of an irreducible scheme is closed. -/
theorem curve_closedPoint_of_ne_generic (dim : topologicalKrullDim C ≤ 1) {x : C}
    (h : x ≠ genericPoint C) : IsClosed ({x} : Set C) := by
  have bound (y : C) : Order.coheight y ≤ 1 := by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim y).trans dim
  apply TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one bound
  apply (bound x).antisymm
  rw [Order.one_le_iff_pos,Order.coheight_pos]
  intro max
  exact h (Specializes.antisymm (max (genericPoint_specializes x)) (genericPoint_specializes x)).eq

/-- A continuous image of a Noetherian sober space in a curve that misses the
generic point is finite. Each irreducible component maps to a single closed point. -/
private theorem finite_image_off_generic {Z : Type*} [TopologicalSpace Z] [T0Space Z]
    [QuasiSober Z] [NoetherianSpace Z] (f : Z → C) (hf : Continuous f)
    (dim : topologicalKrullDim C ≤ 1) (off : ∀ z, f z ≠ genericPoint C) :
    (Set.range f).Finite := by
  let S := f '' genericPoints Z
  have fin : S.Finite := (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).image f
  have cl : IsClosed S := by
    have eq : ⋃ x ∈ S, ({x} : Set C) = S := by simp
    rw [← eq]
    apply fin.isClosed_biUnion
    rintro _ ⟨z,_,rfl⟩
    exact curve_closedPoint_of_ne_generic dim (off z)
  apply fin.subset
  rintro _ ⟨z,rfl⟩
  have m : z ∈ closure (genericPoints Z) := by rw [genericPoints.closure]; trivial
  exact cl.closure_eq ▸ image_closure_subset_closure_image hf ⟨z,m,rfl⟩

variable (F : Sheaf C.smallEtaleTopology AddCommGrpCat.{0}) (U : C.Etale)
local notation "Ab" => AddCommGrpCat.{0}

/-- Points of a test object where a section vanishes on an étale neighbourhood. -/
private def zeroLocusOfSection (a : F.obj.obj (op U)) : Set U.left :=
  {x | ∃ (V : C.Etale) (j : V ⟶ U), x ∈ Set.range j.left ∧ F.obj.map j.op a = 0}

omit [IrreducibleSpace C] in
private theorem etaleOverArrow {V : C.Etale} (j : V ⟶ U) : Etale j.left := by
  have : Etale (j.left ≫ U.hom) := (MorphismProperty.Over.w j).symm ▸ V.prop
  exact Etale.of_comp j.left U.hom

omit [IrreducibleSpace C] in
private theorem zeroLocusOfSection_open (a : F.obj.obj (op U)) :
    IsOpen (zeroLocusOfSection F U a) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨V,j,hx,hj⟩
  have := etaleOverArrow U j
  exact ⟨Set.range j.left,fun _ h ↦ ⟨V,j,h,hj⟩,j.left.isOpenMap.isOpen_range,hx⟩

private theorem zeroLocusOfSection_generic (a : F.obj.obj (op U))
    (zero : IsZero ((Scheme.pointSmallEtale (geometricPoint (genericPoint C))).sheafFiber.obj F))
    (y : U.left) (hy : U.hom y = genericPoint C) : y ∈ zeroLocusOfSection F U a := by
  let p := geometricPoint (genericPoint C)
  let P := Scheme.pointSmallEtale p
  obtain ⟨v,hv⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective p
    (geometricPoint_image _) U ⟨y,hy⟩
  let ξ : Spec (.of (SeparableClosure (C.residueField (genericPoint C)))) := default
  have : Subsingleton ↑((P.presheafFiber (A := Ab)).obj F.obj) := AddCommGrpCat.subsingleton_of_isZero zero
  obtain ⟨W,j,w,hw,eq⟩ := (P.toPresheafFiber_eq_iff' U v a 0).mp (Subsingleton.elim _ _)
  refine ⟨W,j,⟨w.left ξ,?_⟩,by simpa only [map_zero] using eq⟩
  exact (congrArg (fun t : P.fiber.obj U ↦ t.left ξ) hw).trans (congrArg Subtype.val hv)

omit [IrreducibleSpace C] in
private theorem unit_zero_off_image {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (p : Spec (.of Ω) ⟶ C) (a : F.obj.obj (op U))
    (off : p default ∉ U.hom '' (zeroLocusOfSection F U a)ᶜ) :
    ((Scheme.pointSmallEtale p).skyscraperSheafAdjunction.unit.app F).hom.app (op U) a = 0 := by
  let P := Scheme.pointSmallEtale p
  let M := P.presheafFiber.obj F.obj
  let e := Concrete.productEquiv (fun _ : P.fiber.obj U ↦ M)
  apply e.injective
  funext v
  simp only [e,Concrete.productEquiv_apply_apply,map_zero]
  have mem : v.left (default : Spec (.of Ω)) ∈ zeroLocusOfSection F U a := by
    by_contra h
    exact off ⟨_,h,(Scheme.pointSmallEtaleFiberObjToPreimage p rfl v).property⟩
  obtain ⟨V,j,⟨w,hw⟩,hj⟩ := mem
  have := etaleOverArrow U j
  obtain ⟨l,hl,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed j.left v.left w hw
  let t : P.fiber.obj V := Over.homMk l (by
    change l ≫ V.hom = p
    rw [← MorphismProperty.Over.w j, ← Category.assoc, hl]
    exact Over.w v)
  have ht : P.fiber.map j t = v := Over.OverMorphism.ext hl
  have coord : ((P.skyscraperSheafAdjunction.unit.app F).hom.app (op U)) ≫
      Pi.π (fun _ : P.fiber.obj U ↦ M) v = P.toPresheafFiber U v F.obj := by
    exact (P.skyscraperPresheafHomEquiv_app_π (P := F.obj) (𝟙 M) U v).trans (Category.comp_id _)
  calc
    _ = P.toPresheafFiber U v F.obj a := ConcreteCategory.congr_hom coord a
    _ = 0 := by rw [← ht, ← P.toPresheafFiber_w_apply j t F.obj a, hj, map_zero]

/-- A single geometric generic stalk suffices. On any quasi-compact test
object, only finitely many of the closed-point skyscraper units can be nonzero. -/
theorem curveSection_skyscraperGerms_finiteSupport [IsLocallyNoetherian C]
    (dim : topologicalKrullDim C ≤ 1)
    (zero : IsZero ((Scheme.pointSmallEtale (geometricPoint (genericPoint C))).sheafFiber.obj F))
    {ι Ω : Type} [Field Ω] [IsSepClosed Ω] (p : ι → (Spec (.of Ω) ⟶ C))
    (distinct : Function.Injective fun i ↦ p i default)
    [CompactSpace U.left] (a : F.obj.obj (op U)) :
    ∃ t : Finset ι, ∀ i ∉ t,
      ((Scheme.pointSmallEtale (p i)).skyscraperSheafAdjunction.unit.app F).hom.app (op U) a = 0 := by
  classical
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian (Y := C) U.hom
  have : IsNoetherian U.left := {}
  let Z := (zeroLocusOfSection F U a)ᶜ
  have closed : IsClosed Z := (zeroLocusOfSection_open F U a).isClosed_compl
  have : QuasiSober Z := closed.isClosedEmbedding_subtypeVal.quasiSober
  let f := fun z : Z ↦ U.hom z.val
  have fin := finite_image_off_generic (C := C) f (U.hom.continuous.comp continuous_subtypeVal) dim
    (fun z h ↦ z.property (zeroLocusOfSection_generic F U a zero z.val h))
  have pre := fin.preimage distinct.injOn
  refine ⟨pre.toFinset,fun i hi ↦ unit_zero_off_image F U (p i) a ?_⟩
  rintro ⟨z,hz,he⟩
  exact hi (pre.mem_toFinset.mpr ⟨⟨z,hz⟩,he⟩)

end DimensionGrowth.EtaleCompactSections
