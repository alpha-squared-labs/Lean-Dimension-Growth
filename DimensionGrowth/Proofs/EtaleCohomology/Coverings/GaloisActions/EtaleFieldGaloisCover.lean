/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteCoverDirectImage
public import TauCeti.RingTheory.Etale.Field
public import Mathlib.FieldTheory.Galois.GaloisClosure

/-! Finite Galois extensions form a cofinal family of nonempty étale
neighbourhoods over a field. Invariant sections on such a cover descend
on the full small étale site. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleField
open EtaleCompactSections AffineEtaleStalk
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K : Type) [Field K]
local notation "S" => Spec (CommRingCat.of K)

abbrev galoisObject (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] : (S).Etale :=
  siteObject K L (Algebra.Etale.of_isSeparable K L)

section Pointed
local notation "Ω" => SeparableClosure K
local notation "s₀" => Spec.map (CommRingCat.ofHom (algebraMap K Ω))
local notation "Φ" => Scheme.pointSmallEtale s₀

/-- The lift of the geometric point determined by a subextension of the
chosen separable closure. -/
def galoisPoint (L : FiniteGaloisIntermediateField K Ω) : (Φ).fiber.obj (galoisObject K L) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap L Ω))) (by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    exact congrArg (fun h : K →+* Ω ↦ Spec.map (CommRingCat.ofHom h)) (IsScalarTower.algebraMap_eq K L Ω).symm)

/-- Every specified geometric lift in the small étale site over a field
factors through a finite Galois subextension of its separable closure. -/
theorem exists_pointed_galois_neighbourhood (U : (S).Etale) (x : (Φ).fiber.obj U) :
    ∃ (L : FiniteGaloisIntermediateField K Ω) (h : galoisObject K L ⟶ U),
      (Φ).fiber.map h (galoisPoint K L) = x := by
  let q : Spec (.of Ω) ⟶ U.left := x.left
  obtain ⟨C,j,_,hj,_⟩ := Scheme.exists_affine_mem_range_and_range_subset (x := q default) (U := ⊤) (by simp)
  have range : Set.range q ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    rwa [Subsingleton.elim z default]
  let lift := IsOpenImmersion.lift j q range
  have fac : lift ≫ j = q := IsOpenImmersion.lift_fac j q range
  have : Etale U.hom := U.prop
  let a := (Spec.preimage (j ≫ U.hom)).hom
  let : Algebra K C := a.toAlgebra
  have he : Etale (Spec.map (CommRingCat.ofHom a)) := (Spec.map_preimage (j ≫ U.hom)) ▸
    (inferInstance : Etale (j ≫ U.hom))
  have : Algebra.Etale K C := (HasRingHomProperty.Spec_iff (P := @Etale)).mp he
  let g := (Spec.preimage lift).hom
  have over : g.comp a = algebraMap K Ω := by
    have hv : lift ≫ (j ≫ U.hom) = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.hom) fac).trans (Over.w x))
    have eq := congrArg (fun h ↦ (Spec.preimage h).hom) hv
    rw [Spec.preimage_comp, Spec.preimage_map] at eq
    exact eq
  let φ : C →ₐ[K] Ω := { __ := g, commutes' := DFunLike.congr_fun over }
  obtain ⟨t,ht⟩ := (Algebra.FiniteType.out (R := K) (A := C))
  let s : Set Ω := φ '' (t : Set C)
  let : Finite s := (t.finite_toSet.image φ).to_subtype
  let L := FiniteGaloisIntermediateField.adjoin K s
  have all (c : C) : φ c ∈ L.toIntermediateField := by
    have h : Algebra.adjoin K (t : Set C) ≤ L.toIntermediateField.toSubalgebra.comap φ :=
      Algebra.adjoin_le fun z hz ↦ FiniteGaloisIntermediateField.subset_adjoin K s ⟨z,hz,rfl⟩
    apply h
    rw [ht]
    trivial
  let g' := φ.codRestrict L.toIntermediateField.toSubalgebra all
  let h : galoisObject K L ⟶ U := MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom g'.toRingHom) ≫ j) (by
    rw [Category.assoc, ← Spec.map_preimage (j ≫ U.hom), ← Spec.map_comp]
    exact congrArg (fun h : K →+* L ↦ Spec.map (CommRingCat.ofHom h)) g'.comp_algebraMap)
  refine ⟨L,h,Over.OverMorphism.ext ?_⟩
  change Spec.map _ ≫ Spec.map _ ≫ j = q
  rw [← Category.assoc,← Spec.map_comp,← fac]
  exact congrArg (· ≫ j) (Spec.map_preimage lift)

/-- Every inhabited étale test object over K receives a map from the spectrum
of a finite Galois extension in the chosen separable closure of K. -/
theorem exists_galois_neighbourhood (U : (S).Etale) (x : U.left) :
    ∃ L : FiniteGaloisIntermediateField K (SeparableClosure K), Nonempty (galoisObject K L ⟶ U) := by
  obtain ⟨v,_⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective s₀
    (Subsingleton.elim _ default) U ⟨x,Subsingleton.elim (α := (S)) _ _⟩
  obtain ⟨L,h,_⟩ := exists_pointed_galois_neighbourhood K U v
  exact ⟨L,⟨h⟩⟩

end Pointed

variable (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
local notation "T" => galoisObject K L
def deck (g : L ≃ₐ[K] L) : T ⟶ T := siteMap _ _ g.toAlgHom

/-- At every geometric lift, the translates by all field automorphisms
enumerate the entire fibre exactly once. -/
theorem deck_enumerates : enumeratesCoverSheets T (deck K L) := by
  intro s y
  let Ω := SeparableClosure ((S).residueField s)
  generalize hp : geometricPoint s = p at y ⊢
  obtain ⟨f,rfl⟩ : ∃ f : K →+* Ω, Spec.map (CommRingCat.ofHom f) = p :=
    ⟨(Spec.preimage p).hom,Spec.map_preimage p⟩
  let et := Algebra.Etale.of_isSeparable K L
  let E := geometricPointsEquiv K L et f
  let z := E y
  let : Algebra K Ω := f.toAlgebra
  let : Algebra L Ω := z.val.toAlgebra
  let : IsScalarTower K L Ω := .of_algebraMap_eq' z.property.symm
  let iso : (L →ₐ[K] Ω) ≃ {h : L →+* Ω // h.comp (algebraMap K L) = f} :=
    { toFun := fun a ↦ ⟨a.toRingHom,a.comp_algebraMap⟩
      invFun := fun a ↦ { __ := a.val, commutes' := DFunLike.congr_fun a.property }
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e := ((Normal.algHomEquivAut K Ω L).symm.trans iso).trans E.symm
  have eq (g : L ≃ₐ[K] L) : (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))).fiber.map (deck K L g) y = e g := by
    apply E.injective
    change _ = E (E.symm _)
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (geometricPointsEquiv_map et f et g.toAlgHom y)
  exact (funext eq).symm ▸ e.bijective

local notation "J" => (S).smallEtaleTopology
local notation "B" => baseObject S

private theorem cover_mem :
    Sieve.generate (Presieve.singleton (toBase T)) ∈ (J) B := by
  apply (covering_iff _).mpr
  intro x
  exact ⟨T,toBase T,(default : Spec (.of L)),Sieve.le_generate _ _ _ (Presieve.singleton_self _),Subsingleton.elim (α := (S)) _ _⟩

theorem galoisRestriction_injective (F : Sheaf (J) AddCommGrpCat.{0}) :
    Function.Injective (F.obj.map (toBase T).op) :=
  let sheaf := (isSheaf_iff_isSheaf_of_type J _).mp ((sheafCompose J (forget AddCommGrpCat.{0})).obj F).property
  Presieve.isSeparatedFor_singleton.mp ((sheaf.isSheafFor _ (cover_mem K L)).isSeparatedFor)

/-- For an arbitrary abelian sheaf on the small étale site of K, precisely
the automorphism-invariant sections on Spec L come from Spec K. -/
theorem descend_invariant_section (F : Sheaf (J) AddCommGrpCat.{0}) (x : F.obj.obj (op T))
    (fixed : ∀ g, F.obj.map (deck K L g).op x = x) : ∃! y, F.obj.map (toBase T).op y = x := by
  let sheaf := (isSheaf_iff_isSheaf_of_type J _).mp ((sheafCompose J (forget AddCommGrpCat.{0})).obj F).property
  apply (Presieve.isSheafFor_singleton.mp (sheaf.isSheafFor _ (cover_mem K L))) x
  intro W a b _
  let graphs (g : L ≃ₐ[K] L) := prod.lift ((𝟙 T) ≫ deck K L g) (𝟙 T)
  have covers : Sieve.ofArrows (fun _ : L ≃ₐ[K] L ↦ T) graphs ∈ (J) (T ⨯ T) :=
    ((J).ofArrows_mem_over_iff _ _).mp
      (coverSheetGraph_cover T (deck K L) (Over.mk (𝟙 T)) (deck_enumerates K L))
  have eq : F.obj.map (prod.fst : T ⨯ T ⟶ T).op x = F.obj.map prod.snd.op x := by
    apply (sheaf.isSheafFor _ covers).isSeparatedFor.ext
    intro Y f hf
    cases hf with
    | mk i =>
      change F.obj.map (graphs i).op (F.obj.map prod.fst.op x) = F.obj.map (graphs i).op (F.obj.map prod.snd.op x)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      simp only [graphs, prod.lift_fst, prod.lift_snd, Category.id_comp, op_id, Functor.map_id_apply, fixed]
  have pull := congrArg (F.obj.map (prod.lift a b).op) eq
  change F.obj.map a.op x = F.obj.map b.op x
  simpa only [← Functor.map_comp_apply, ← op_comp, prod.lift_fst, prod.lift_snd] using pull

end DimensionGrowth.EtaleField
