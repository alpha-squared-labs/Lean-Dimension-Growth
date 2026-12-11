/-
Adapted from TauCeti, CategoryTheory/Preadditive/FreeYoneda.lean and
CategoryTheory/Sites/SheafCohomology/Cech/Injective.lean.
Copyright (c) 2026 The Tau Ceti contributors. Apache 2.0.
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Injective
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleSliceCohomology
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
/-! Positive Čech exactness for injective sheaves with coefficients in an
arbitrary commutative ring, including finite coefficient rings. This gives
the finite-stage exact complexes in étale cohomological continuity. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex TauCeti.CategoryTheory
namespace DimensionGrowth.EtaleCech
universe v u
variable (Λ : Type v) [CommRing Λ]
section Types

variable {ι : Type v} (S : ι → Type v)

/-- For a family of types `S`, the Čech complex of the presheaf `X ↦ Λ[X]` on types, with values
in the opposite category of Λ-modules, is exact in positive degrees. If some `S i` is
nonempty, the point maps to it and the augmented Čech complex is exact; otherwise every product
`S (a 0) × ⋯ × S (a n)` is empty and every term vanishes. -/
theorem exactAt_cechComplexFunctor_obj_free_op (n : ℕ) :
    ((cechComplexFunctor S).obj (ModuleCat.free.{v} Λ).op).ExactAt (n + 1) := by
  by_cases h : ∃ i, Nonempty (S i)
  · obtain ⟨i, ⟨s⟩⟩ := h
    exact ((quasiIso_cechAugmentation_iff S Types.isTerminalPUnit _).1
      (quasiIso_cechAugmentation_of_hom S Types.isTerminalPUnit _ (i₀ := i)
        (TypeCat.ofHom fun _ ↦ s))).2 n
  · push Not at h
    refine ShortComplex.exact_of_isZero_X₂ _ ?_
    -- The middle Čech term is the product over all tuples of members.
    change IsZero (∏ᶜ fun a : Fin (n + 2) → ι ↦
      (ModuleCat.free.{v} Λ).op.obj (op (∏ᶜ fun j ↦ S (a j))))
    refine (IsZero.iff_id_eq_zero _).2 (Pi.hom_ext _ _ fun a ↦ IsZero.eq_of_tgt ?_ _ _)
    have : IsEmpty (∏ᶜ fun j ↦ S (a j)) :=
      ⟨fun x ↦ (h (a 0)).false ((Pi.π (fun j ↦ S (a j)) 0).hom x)⟩
    have : Subsingleton ((ModuleCat.free Λ).obj (∏ᶜ fun j ↦ S (a j))) :=
      inferInstanceAs (Subsingleton ((∏ᶜ fun j ↦ S (a j)) →₀ Λ))
    exact (ModuleCat.isZero_iff_subsingleton.mpr inferInstance).op

end Types

section Presheaf

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {ι : Type v} (U : ι → C)

def moduleFreeYonedaHomIso (P : Cᵒᵖ ⥤ ModuleCat.{v} Λ) :
    (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free Λ)).op ⋙
        preadditiveYoneda.obj P ≅ P ⋙ forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v} ⋙ AddCommGrpCat.uliftFunctor.{u} :=
  NatIso.ofComponents (fun X ↦ AddEquiv.toAddCommGrpIso
    { ((Adjunction.whiskerRight Cᵒᵖ (ModuleCat.adj Λ)).homEquiv _ _).trans
        (yonedaEquiv.trans Equiv.ulift.symm) with
      map_add' := fun _ _ ↦ rfl }) fun {X X'} g ↦ by
    ext f
    exact congrArg ULift.up <| (congrArg yonedaEquiv
      (Adjunction.homEquiv_naturality_left _ _ _)).trans (yonedaEquiv_naturality _ _).symm

/-- The Čech complex of the presheaf `X ↦ Λ[X]` of free module presheaves on representables, with
values in the opposite category of presheaves of abelian groups, is exact in positive degrees.
Evaluated at an object `W`, it is the Čech complex of `S ↦ Λ[S]` on types for the family of sets
`Hom(W, U i)`. -/
theorem exactAt_cechComplexFunctor_obj_freeYoneda_op (n : ℕ) :
    ((cechComplexFunctor U).obj
      (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free.{v} Λ)).op).ExactAt
        (n + 1) := by
  rw [HomologicalComplex.exactAt_iff, ← ShortComplex.exact_unop_iff,
    ShortComplex.exact_iff_evaluation]
  intro W
  -- Evaluation commutes with taking the unop of a short complex.
  change (((((evaluation Cᵒᵖ (ModuleCat.{v} Λ)).obj W).op.mapHomologicalComplex
    _).obj ((cechComplexFunctor U).obj
      (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free.{v} Λ)).op)).sc
        (n + 1)).unop.Exact
  rw [ShortComplex.exact_unop_iff]
  have (n : ℕ) : PreservesLimitsOfShape (Discrete (Fin (n + 1) → ι))
      ((evaluation Cᵒᵖ (ModuleCat.{v} Λ)).obj W).op :=
    preservesLimitsOfShape_op _ _
  have e := (cechComplexFunctorMapIso U ((evaluation Cᵒᵖ (ModuleCat.{v} Λ)).obj W).op).app
    (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free.{v} Λ)).op
  refine (exactAt_iff_of_quasiIsoAt e.hom _).2 ?_
  -- Evaluation of a representable is the hom functor `Hom(W.unop, -)`.
  change ((cechComplexFunctor U).obj ((coyoneda.obj W).op ⋙
    (ModuleCat.free.{v} Λ).op)).ExactAt (n + 1)
  rw [Functor.exactAt_cechComplexFunctor_obj_comp_iff _ _ _
    (fun _ _ ↦ inferInstance)]
  exact exactAt_cechComplexFunctor_obj_free_op Λ _ n

/-- **The Čech complex of an injective presheaf is exact in positive degrees**, for every family
`U`. It is obtained by applying the exact functor `Hom(-, P)` to the Čech complex of the free
module presheaves on representables. -/
theorem exactAt_cechComplexFunctor_obj_of_injective (P : Cᵒᵖ ⥤ (ModuleCat.{v} Λ)) [Injective P]
    (n : ℕ) : ((cechComplexFunctor U).obj P).ExactAt (n + 1) := by
  have := (Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj P).1 inferInstance
  have := Functor.preservesHomology_of_preservesEpis_and_kernels (preadditiveYoneda.obj P)
  have : PreservesLimitsOfSize.{v, v} (preadditiveYoneda.obj P) := preservesLimitsOfSize_shrink _
  have h₀ : (((preadditiveYoneda.obj P).mapHomologicalComplex _).obj ((cechComplexFunctor U).obj
      (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free.{v} Λ)).op)).ExactAt (n + 1) :=
    (exactAt_cechComplexFunctor_obj_freeYoneda_op Λ U n).map (preadditiveYoneda.obj P)
  have h₁ := (exactAt_iff_of_quasiIsoAt ((cechComplexFunctorMapIso U
    (preadditiveYoneda.obj P)).app (yoneda ⋙
      (Functor.whiskeringRight _ _ _).obj (ModuleCat.free.{v} Λ)).op).hom (n + 1)).1 h₀
  have h₂ := (exactAt_iff_of_quasiIsoAt ((cechComplexFunctor U).mapIso
    (moduleFreeYonedaHomIso Λ P)).hom (n + 1)).1 h₁
  have h₃ := (exactAt_iff_of_quasiIsoAt ((cechComplexFunctorMapIso U
    (forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v} ⋙ AddCommGrpCat.uliftFunctor.{u})).app P).hom (n + 1)).2 h₂
  exact (ShortComplex.exact_map_iff_of_faithful _ (forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v} ⋙ AddCommGrpCat.uliftFunctor.{u})).1 h₃

/-- The Čech complex of an injective module sheaf for any family is exact in positive degrees:
its underlying presheaf is injective, since sheafification preserves monomorphisms. -/
theorem exactAt_cechComplexFunctor_obj_obj_of_injective {J : GrothendieckTopology C}
    [HasSheafify J (ModuleCat.{v} Λ)] (I : Sheaf J (ModuleCat.{v} Λ)) [Injective I] (n : ℕ) :
    ((cechComplexFunctor U).obj I.obj).ExactAt (n + 1) := by
  have : Injective I.obj := (sheafificationAdjunction J _).map_injective I inferInstance
  exact exactAt_cechComplexFunctor_obj_of_injective Λ U I.obj n

end Presheaf

section Filtered

variable {C : Type*} [Category.{0} C] [HasFiniteProducts C]
  {J : Type} [SmallCategory J] [IsFiltered J] {R : Type} [CommRing R]
  {α : Type} [Finite α] (U : α → C) (P : Cᵒᵖ ⥤ J ⥤ ModuleCat.{0} R)

/-- For a finite family of charts, the Čech complex of a filtered colimit
of module presheaves is exact in every degree where all its stages are exact.
Finiteness is used for the products over tuples of charts in each degree. -/
theorem filteredCech_exact (n : ℕ)
    (h : ∀ j : J, ((cechComplexFunctor U).obj
      (P ⋙ (evaluation J (ModuleCat R)).obj j)).ExactAt n) :
    ((cechComplexFunctor U).obj (P ⋙ colim)).ExactAt n := by
  classical
  let K := (cechComplexFunctor U).obj P
  let L := (colim : (J ⥤ ModuleCat.{0} R) ⥤ ModuleCat R)
  have hex : K.ExactAt n := by
    rw [HomologicalComplex.exactAt_iff, ShortComplex.exact_iff_evaluation]
    intro j
    let E := (evaluation J (ModuleCat R)).obj j
    change ((E.mapHomologicalComplex _).obj K).ExactAt n
    exact (exactAt_iff_of_quasiIsoAt ((cechComplexFunctorMapIso U E).app P).hom n).2 (h j)
  have (p : ℕ) : PreservesLimitsOfShape (Discrete (Fin (p + 1) → α)) L := by
    let := Fintype.ofFinite α
    dsimp [L]
    infer_instance
  exact (exactAt_iff_of_quasiIsoAt ((cechComplexFunctorMapIso U L).app P).hom n).1
    (hex.map L)

end Filtered

section Etale
open AlgebraicGeometry DimensionGrowth.EtaleCompactSections
attribute [local instance] DimensionGrowth.ArtinSchreierTwist.sliceDense DimensionGrowth.ArtinSchreierTwist.sliceSheafify
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {X : Scheme.{0}}
  (T : X.Etale) (I : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) [Injective I]
/-- Restriction to an étale chart preserves injectivity of module sheaves. -/
theorem injective_etaleStage : Injective ((arithmeticPullback T.hom (ModuleCat.{0} R)).obj I) := by
  let P := X.smallEtaleTopology.overPullback (ModuleCat.{0} R) T ⋙ (sliceSheafEquiv (ModuleCat.{0} R) T).functor
  have : (X.smallEtaleTopology.overPullback (ModuleCat.{0} R) T).PreservesInjectiveObjects :=
    DimensionGrowth.EtaleSlice.restriction_preservesInjectives T R X.smallEtaleTopology
  have : P.PreservesInjectiveObjects := inferInstanceAs
    (X.smallEtaleTopology.overPullback (ModuleCat.{0} R) T ⋙ (sliceSheafEquiv (ModuleCat.{0} R) T).functor).PreservesInjectiveObjects
  let E := ((arithmeticPullbackOverIso (ModuleCat.{0} R) T).app I)
  have : Injective (P.obj I) := P.injective_obj I
  exact Injective.of_iso E.symm inferInstance

/-- At each étale stage, the actual pullback of an injective coefficient
sheaf has no positive Čech cohomology for any family of charts. -/
theorem etaleStage_exact {α : Type} (W : α → T.left.Etale) (n : ℕ) :
    ((cechComplexFunctor W).obj ((arithmeticPullback T.hom (ModuleCat.{0} R)).obj I).obj).ExactAt (n+1) := by
  have := injective_etaleStage T I
  exact exactAt_cechComplexFunctor_obj_obj_of_injective R W _ n
end Etale
end DimensionGrowth.EtaleCech
