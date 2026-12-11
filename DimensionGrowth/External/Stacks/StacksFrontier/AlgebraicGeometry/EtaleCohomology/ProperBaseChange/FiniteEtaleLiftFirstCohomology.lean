/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.AffineAnalogProper.FiniteDirectImageEffacement
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FirstCohomologyKilling.FiniteEtaleCover
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperHenselianFirstCohomology
import StacksCore.Tactic.EgaSgaAttribute

/-! First cohomology with finite constant coefficients through finite étale lifting (Stacks
0A5G). -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite AlgebraicGeometry

universe u

namespace Stacks.EtaleCohomology

/-- **Every nonempty closed subset of a scheme universally closed over a local ring meets the
closed fibre.** Its image in `Spec A` is closed and nonempty, so it contains the closed point,
which every point of `Spec A` specializes to. -/
theorem exists_closedFibreInclusion_mem_of_isClosed (A : Type u) [CommRing A] [IsLocalRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [UniversallyClosed f] (C : Set X) (hC : IsClosed C)
    (hne : C.Nonempty) : ∃ z, (closedFibreInclusion A f).base z ∈ C := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨x', hx', hfx'⟩ := (IsLocalRing.specializes_closedPoint (f.base x)).mem_closed
    (f.isClosedMap C hC) ⟨x, hx, rfl⟩
  let := Ideal.Quotient.field (IsLocalRing.maximalIdeal A)
  have : IsLocalHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A)) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  let k₀ : Spec (.of (A ⧸ IsLocalRing.maximalIdeal A)) :=
    IsLocalRing.closedPoint (A ⧸ IsLocalRing.maximalIdeal A)
  have hk : f.base x' = (residueFieldPoint A).base k₀ := by
    rw [hfx']
    exact (IsLocalRing.comap_closedPoint (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A))).symm
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x' k₀ hk
  exact ⟨z, hz ▸ hx'⟩

/-- **The meeting property passes to the base change along a universally closed morphism.** If
every nonempty closed subset of `X` meets the image of `i : Z ⟶ X`, and `f : Y ⟶ X` is
universally closed, then every nonempty closed subset of `Y` meets the image of
`Y ×_X Z ⟶ Y`. -/
theorem exists_pullback_fst_mem_of_isClosed {X Y Z : Scheme.{u}} (i : Z ⟶ X)
    (hmeet : ∀ C : Set X, IsClosed C → C.Nonempty → ∃ z, i.base z ∈ C) (f : Y ⟶ X)
    [UniversallyClosed f] (C : Set Y) (hC : IsClosed C) (hne : C.Nonempty) :
    ∃ z, (pullback.fst f i).base z ∈ C := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨z, y, hy, hyz⟩ := hmeet _ (f.isClosedMap C hC) ⟨f.base x, x, hx, rfl⟩
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback y z hyz
  exact ⟨w, hw ▸ hy⟩

section DirectImage

attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

variable {X Y Z : Scheme.{u}}

/-- In a commutative square `a ≫ b = c ≫ d` of abelian groups, `c` is surjective as soon as `a`
and `b` are surjective and `d` is injective. -/
theorem surjective_of_comp_eq_comp {A B C D : AddCommGrpCat.{u + 1}} (a : A ⟶ B) (b : B ⟶ D)
    (c : A ⟶ C) (d : C ⟶ D) (h : a ≫ b = c ≫ d) (ha : Function.Surjective a)
    (hb : Function.Surjective b) (hd : Function.Injective d) : Function.Surjective c := by
  intro y
  obtain ⟨x, hx⟩ := (hb.comp ha) (d y)
  refine ⟨x, hd ?_⟩
  rwa [← ConcreteCategory.comp_apply c d x, ← h, ConcreteCategory.comp_apply]

/-- An étale scheme with finite structure morphism stays one under base change. -/
theorem isFinite_smallEtaleBaseChange_obj_hom {X Y : Scheme.{u}} (f : Y ⟶ X) (V : X.Etale)
    [IsFinite V.hom] : IsFinite ((smallEtaleBaseChange f).obj V).hom :=
  inferInstanceAs (IsFinite (pullback.snd V.hom f))

/-- The comparison of the two composite direct images around the base change square of
`f : Y ⟶ X` along `i : Z ⟶ X`, as a 2-square. -/
def directImageCompTwoSquare {X Y : Scheme.{u}} (i : Z ⟶ X) (f : Y ⟶ X) :
    TwoSquare (etaleAbelianDirectImage.{u, 0} (pullback.fst f i))
      (etaleAbelianDirectImage.{u, 0} (pullback.snd f i)) (etaleAbelianDirectImage.{u, 0} f)
      (etaleAbelianDirectImage.{u, 0} i) :=
  TwoSquare.mk _ _ _ _
    ((etaleAbelianDirectImageCompIso'.{u, 0} (pullback.fst f i) f
        (pullback.fst f i ≫ f) rfl).hom ≫
      (etaleAbelianDirectImageCompIso'.{u, 0} (pullback.snd f i) i
        (pullback.fst f i ≫ f) pullback.condition).inv)

/-- The comparison of the two composite direct images around the base change square of
`f : Y ⟶ X` along `i : Z ⟶ X` is an isomorphism. -/
instance {X Y : Scheme.{u}} (i : Z ⟶ X) (f : Y ⟶ X) :
    IsIso (directImageCompTwoSquare i f) :=
  inferInstanceAs (IsIso ((etaleAbelianDirectImageCompIso'.{u, 0} (pullback.fst f i) f
      (pullback.fst f i ≫ f) rfl).hom ≫
    (etaleAbelianDirectImageCompIso'.{u, 0} (pullback.snd f i) i
      (pullback.fst f i ≫ f) pullback.condition).inv))

/-- **The unit along `i` at a direct image, followed by the base change map, is the direct image
of the unit along `Y ×_X Z ⟶ Y`**, up to the comparison of the two composite direct images. This
is the base change map as the mate along the horizontal adjunctions. -/
theorem etaleAbelianDirectImage_map_unit_comp_directImageCompTwoSquare {X Y : Scheme.{u}}
    (i : Z ⟶ X) (f : Y ⟶ X) (Q : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (etaleAbelianDirectImage.{u, 0} f).map
        ((etaleAbelianInverseImageDirectImageAdj.{u, 0} (pullback.fst f i)).unit.app Q) ≫
        (directImageCompTwoSquare i f).app
          ((etaleAbelianInverseImage.{u, 0} (pullback.fst f i)).obj Q) =
      (etaleAbelianInverseImageDirectImageAdj.{u, 0} i).unit.app
          ((etaleAbelianDirectImage.{u, 0} f).obj Q) ≫
        (etaleAbelianDirectImage.{u, 0} i).map
          ((etaleAbelianBaseChange.{u, 0} f i (pullback.fst f i) (pullback.snd f i)
            pullback.condition).app Q) := by
  rw [etaleAbelianBaseChange_eq_mateEquiv_symm_directImageCompIso.{u, 0} f i
    (pullback.fst f i) (pullback.snd f i) pullback.condition (pullback.fst f i ≫ f) rfl
    pullback.condition]
  exact unit_mateEquiv_symm _ _ (directImageCompTwoSquare i f) Q

/-- A component of an isomorphism of abelian sheaves is bijective on sections. -/
theorem bijective_hom_app_of_isIso {X : Scheme.{u}}
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : F ⟶ G) [IsIso φ]
    (U : X.Etale) : Function.Bijective (φ.hom.app (op U)) :=
  ConcreteCategory.bijective_of_isIso (((sheafToPresheaf _ _).map φ).app (op U))

/-- The direct image of the unit along `Y ×_X Z ⟶ Y`, on global sections, is the unit on sections
over the finite étale `Y`-scheme `Y ×_X X`; it is surjective on a finite locally constant sheaf. -/
theorem surjective_etaleAbelianDirectImage_map_unit_app_terminal {X Y P : Scheme.{u}}
    (i' : P ⟶ Y) (f : Y ⟶ X) [(finiteEtaleBaseChange i').Full]
    (Q : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})
    [Stacks.ConstantSheaf.IsFiniteLocallyConstant Y.smallEtaleTopology
      ((sheafCompose Y.smallEtaleTopology (forget AddCommGrpCat.{u + 1})).obj Q)] :
    Function.Surjective (((etaleAbelianDirectImage.{u, 0} f).map
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} i').unit.app Q)).hom.app
        (op (⊤_ X.Etale))) := by
  have := isFinite_terminal_hom X
  exact surjective_etaleAbelianUnit_app_of_isFiniteLocallyConstant i' Q
    (isFinite_smallEtaleBaseChange_obj_hom f (⊤_ X.Etale))

/-- The mate identity of `etaleAbelianDirectImage_map_unit_comp_directImageCompTwoSquare` on
global sections. -/
theorem etaleAbelianDirectImage_map_unit_comp_directImageCompTwoSquare_app {X Y : Scheme.{u}}
    (i : Z ⟶ X) (f : Y ⟶ X) (Q : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    ((etaleAbelianDirectImage.{u, 0} f).map
        ((etaleAbelianInverseImageDirectImageAdj.{u, 0} (pullback.fst f i)).unit.app Q)).hom.app
          (op (⊤_ X.Etale)) ≫
      ((directImageCompTwoSquare i f).app
        ((etaleAbelianInverseImage.{u, 0} (pullback.fst f i)).obj Q)).hom.app (op (⊤_ X.Etale)) =
    ((etaleAbelianInverseImageDirectImageAdj.{u, 0} i).unit.app
        ((etaleAbelianDirectImage.{u, 0} f).obj Q)).hom.app (op (⊤_ X.Etale)) ≫
      ((etaleAbelianDirectImage.{u, 0} i).map
        ((etaleAbelianBaseChange.{u, 0} f i (pullback.fst f i) (pullback.snd f i)
          pullback.condition).app Q)).hom.app (op (⊤_ X.Etale)) :=
  congrArg (fun k => k.hom.app (op (⊤_ X.Etale)))
    (etaleAbelianDirectImage_map_unit_comp_directImageCompTwoSquare i f Q)

/-- The comparison of the two composite direct images is bijective on global sections. -/
theorem bijective_directImageCompTwoSquare_app {X Y : Scheme.{u}} (i : Z ⟶ X) (f : Y ⟶ X)
    (Q : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    Function.Bijective (((directImageCompTwoSquare i f).app
      ((etaleAbelianInverseImage.{u, 0} (pullback.fst f i)).obj Q)).hom.app (op (⊤_ X.Etale))) :=
  bijective_hom_app_of_isIso _ _

/-- The base change map of a finite morphism is injective on global sections after direct image
along `i`. -/
theorem injective_directImage_map_etaleAbelianBaseChange_app {X Y : Scheme.{u}} (i : Z ⟶ X)
    (f : Y ⟶ X) [IsFinite f] (Q : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    Function.Injective (((etaleAbelianDirectImage.{u, 0} i).map
      ((etaleAbelianBaseChange.{u, 0} f i (pullback.fst f i) (pullback.snd f i)
        pullback.condition).app Q)).hom.app (op (⊤_ X.Etale))) := by
  have : IsIso (etaleAbelianBaseChange.{u, 0} f i (pullback.fst f i) (pullback.snd f i)
      pullback.condition) :=
    isIso_etaleAbelianBaseChange_of_isPullback_of_isFinite f i _ _ (IsPullback.of_hasPullback f i)
  exact (bijective_hom_app_of_isIso _ _).1

/-- **Restriction of global sections of `f_* Q` to `Z` is surjective**, for `f : Y ⟶ X` finite and
`Q` a finite locally constant sheaf on `Y_étale`, when base change along `Y ×_X Z ⟶ Y` is full on
finite étale covers. By the base change isomorphism `(f_* Q)|_Z ≅ f'_* (Q|_{Y ×_X Z})` (Stacks
0959), read as the mate along the two horizontal adjunctions
(`etaleAbelianDirectImage_map_unit_comp_directImageCompTwoSquare`), the unit of `f_* Q` on global
sections is the unit of `Q` on sections over the finite étale `Y`-scheme `Y ×_X X`, up to
isomorphisms. -/
theorem surjective_etaleAbelianUnit_app_directImage_terminal {X Y : Scheme.{u}} (i : Z ⟶ X)
    (f : Y ⟶ X) [IsFinite f] [(finiteEtaleBaseChange (pullback.fst f i)).Full]
    (Q : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})
    [Stacks.ConstantSheaf.IsFiniteLocallyConstant Y.smallEtaleTopology
      ((sheafCompose Y.smallEtaleTopology (forget AddCommGrpCat.{u + 1})).obj Q)] :
    Function.Surjective (((etaleAbelianInverseImageDirectImageAdj.{u, 0} i).unit.app
      ((etaleAbelianDirectImage.{u, 0} f).obj Q)).hom.app (op (⊤_ X.Etale))) :=
  surjective_of_comp_eq_comp _ _ _ _
    (etaleAbelianDirectImage_map_unit_comp_directImageCompTwoSquare_app i f Q)
    (surjective_etaleAbelianDirectImage_map_unit_app_terminal (pullback.fst f i) f Q)
    (bijective_directImageCompTwoSquare_app i f Q).2
    (injective_directImage_map_etaleAbelianBaseChange_app i f Q)

/-- **Restriction `H¹(X, f_* M) ⟶ H¹(Z, (f_* M)|_Z)` is surjective for `f` finite and `M` a finite
abelian group**, when base change along `Y ×_X Z ⟶ Y` is an equivalence of categories of finite
étale covers and every nonempty closed subset of `Y` meets its image.

A class `ζ` is read on `Y ×_X Z` (Stacks 0959 and the finiteness of `Y ×_X Z ⟶ Z`), where it dies
on the base change of a surjective finite étale `π : W ⟶ Y`
(`exists_finite_etale_surjective_restriction_eq_zero`); hence `ζ` dies in
`(f_* π_* π⁻¹ M)|_Z` (`comp_directImage_unit_eq_zero_of_restriction_eq_zero`). The short exact
sequence `f_*` of `0 → M → π_* π⁻¹ M → Q → 0` has quotient `f_* Q`, on whose global sections
restriction to `Z` is surjective: by the base change isomorphism, read as the mate along the two
horizontal adjunctions (`etaleAbelianBaseChange_eq_mateEquiv_symm_directImageCompIso`), it is
restriction of the sections of the finite locally constant sheaf `Q` over the finite étale
`Y`-scheme `Y ×_X X`. So `ζ` is the restriction of a boundary
(`exists_etaleCohomologyRestrictionMap_one_eq_of_comp_eq_zero`). -/
theorem surjective_etaleCohomologyRestrictionMap_directImage_constantSheaf_one {X Y : Scheme.{u}}
    (i : Z ⟶ X) (f : Y ⟶ X) [IsFinite f]
    [(finiteEtaleBaseChange (pullback.fst f i)).IsEquivalence]
    (hmeet : ∀ C : Set Y, IsClosed C → C.Nonempty → ∃ z, (pullback.fst f i).base z ∈ C)
    (M : AddCommGrpCat.{u + 1}) [Finite M] :
    Function.Surjective (etaleCohomologyRestrictionMap.{u, 0, u + 1} i
      ((etaleAbelianDirectImage.{u, 0} f).obj
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj M)) 1) := by
  intro ζ
  let A := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj M
  have sq := IsPullback.of_hasPullback f i
  let θ := finiteDirectImageTransport f i (pullback.fst f i) (pullback.snd f i) sq A 1 ζ
  let cI := (etaleAbelianInverseImageConstantIso.{u, 0} (pullback.fst f i)).app M
  obtain ⟨W, π, hπf, hπe, hπs, hres⟩ := exists_finite_etale_surjective_restriction_eq_zero
    (pullback.fst f i) hmeet M (θ.comp (Ext.mk₀ cI.hom) (add_zero 1))
  have h0 : etaleCohomologyRestrictionMap.{u, 0, u + 1} (pullback.snd π (pullback.fst f i)) _ 1
      θ = 0 := by
    rw [etaleCohomologyRestrictionMap_comp_mk₀.{u, 0, u + 1}] at hres
    exact (Stacks.ExtAdjunction.comp_mk₀_eq_zero_iff_of_isIso _ _).1 hres
  have hk := comp_directImage_unit_eq_zero_of_restriction_eq_zero f i (pullback.fst f i)
    (pullback.snd f i) sq π (pullback.fst π (pullback.fst f i))
    (pullback.snd π (pullback.fst f i)) (IsPullback.of_hasPullback _ _) A 1 ζ h0
  have : Mono ((etaleAbelianInverseImageDirectImageAdj.{u, 0} π).unit.app A) :=
    mono_etaleAbelianUnit_of_surjective π A
  let S₀ := ShortComplex.mk ((etaleAbelianInverseImageDirectImageAdj.{u, 0} π).unit.app A)
    (cokernel.π _) (cokernel.condition _)
  have hS₀ : S₀.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have : (etaleAbelianDirectImage.{u, 0} f).IsRightAdjoint :=
    (etaleAbelianInverseImageDirectImageAdj.{u, 0} f).isRightAdjoint
  have hS := hS₀.map_of_exact (etaleAbelianDirectImage.{u, 0} f)
  have := isFiniteLocallyConstant_forget_cokernel_unit π M
  exact exists_etaleCohomologyRestrictionMap_one_eq_of_comp_eq_zero i hS
    ((surjective_etaleCohomologyRestrictionMap_zero_iff i
      ((etaleAbelianDirectImage.{u, 0} f).obj S₀.X₃)).2
        (surjective_etaleAbelianUnit_app_directImage_terminal i f S₀.X₃)) ζ hk

end DirectImage

end Stacks.EtaleCohomology

end
