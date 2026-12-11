/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.GluedTwistAlgebra.Assemble
public import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Restrict
public import StacksFrontier.AlgebraicGeometry.Morphism.ChartPullback
public import StacksFrontier.AlgebraicGeometry.ProjTwistCompTwistMap.Comp
public import StacksFrontier.AlgebraicGeometry.TwistLocality.Basic
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Pullback

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ProjShared
open Stacks.AlgebraicGeometry.ProjTwistChain
open Stacks.AlgebraicGeometry.ProjTwistCompare
open Stacks.AlgebraicGeometry.RelativeProj
open Stacks.AlgebraicGeometry.RelativeProjBridge
open Stacks.AlgebraicGeometry.RelativeProjTwists
open Stacks.AlgebraicGeometry.RelativeProjMapDomain
open Stacks.AlgebraicGeometry.Tag07ZGMorphism

namespace Stacks.AlgebraicGeometry.Tag07ZGTwist


universe u

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S}

/-! ### The relative twists and their chart identifications -/

/-- **The `n`-th twist of a relative projective spectrum**: the `n`-th homogeneous piece of the
glued graded algebra of Tag 01NR. -/
public abbrev relativeTwist (A : SheafGradedAlgebra S) (n : ℤ) :
    (relativeProj A).scheme.Modules :=
  (GluedTwistAlgebra.twistDataOfGradedAlgebra A).algebra.piece n

/-- **The transpose of an identification of an inverse image which is itself an identification of
a restriction.** For an open immersion the inverse image and the restriction are identified by
`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`, so an identification of the
restriction gives one of the inverse image; its transpose is the unit of the
restriction--direct-image adjunction followed by the direct image of the given identification,
with no trace of the inverse image left. -/
public theorem transpose_restrictIso {X Y : Scheme.{u}} (a : X ⟶ Y) [IsOpenImmersion a]
  (M : Y.Modules)
    (K : X.Modules) (E : (Scheme.Modules.restrictFunctor a).obj M ≅ K) :
    PushforwardCocycle.transpose a M
        (((Scheme.Modules.restrictFunctorIsoPullback a).app M).symm ≪≫ E).hom =
      (Scheme.Modules.restrictAdjunction a).unit.app M ≫
        (Scheme.Modules.pushforward a).map E.hom := by
  calc PushforwardCocycle.transpose a M
        (((Scheme.Modules.restrictFunctorIsoPullback a).app M).symm ≪≫ E).hom
      = ((Scheme.Modules.restrictAdjunction a).unit.app M ≫
            (Scheme.Modules.pushforward a).map
              ((Scheme.Modules.restrictFunctorIsoPullback a).hom.app M)) ≫
          (Scheme.Modules.pushforward a).map
            (((Scheme.Modules.restrictFunctorIsoPullback a).app M).inv ≫ E.hom) := by
        rw [ProjTwistTheta.restrictUnit_comp_map_restrictFunctorIsoPullback a M]
        rfl
    _ = (Scheme.Modules.restrictAdjunction a).unit.app M ≫
          (Scheme.Modules.pushforward a).map E.hom := by
        rw [Category.assoc, ← Functor.map_comp, Iso.app_inv, Iso.hom_inv_id_app_assoc]

/-- The adjoint transpose together with its restriction-unit formula. -/
structure RestrictionTranspose {X Y : Scheme.{u}} (a : X ⟶ Y) [IsOpenImmersion a]
    (M : Y.Modules) (K : X.Modules) (E : (Scheme.Modules.restrictFunctor a).obj M ≅ K) where
  pullbackIso : (Scheme.Modules.pullback a).obj M ≅ K
  map : M ⟶ (Scheme.Modules.pushforward a).obj K
  eq_transpose : map = PushforwardCocycle.transpose a M pullbackIso.hom
  eq_unit : map = (Scheme.Modules.restrictAdjunction a).unit.app M ≫ (Scheme.Modules.pushforward
    a).map E.hom

/-- Transpose the given identification on an open immersion. -/
def RestrictionTranspose.ofIso {X Y : Scheme.{u}} (a : X ⟶ Y) [IsOpenImmersion a]
    (M : Y.Modules) (K : X.Modules) (E : (Scheme.Modules.restrictFunctor a).obj M ≅ K) :
    RestrictionTranspose a M K E :=
  ⟨((Scheme.Modules.restrictFunctorIsoPullback a).app M).symm ≪≫ E,
    PushforwardCocycle.transpose a M (((Scheme.Modules.restrictFunctorIsoPullback a).app M).symm
      ≪≫ E).hom,
    rfl, transpose_restrictIso a M K E⟩

/-- The restriction transpose for the chart of the relative twist. -/
def chartTransposeData (A : SheafGradedAlgebra S) (n : ℤ) (U : S.affineOpens) :=
  RestrictionTranspose.ofIso ((relativeProj A).chart U.val U.property) (relativeTwist A n)
    (twistingSheaf (A.grading U.val) n)
    ((GluedTwistAlgebra.twistDataOfGradedAlgebra A).chartData.chartIso U.val U.property n)

/-- **The inverse image of the `n`-th relative twist along the chart over an affine open `U` of the
base is the absolute `n`-th twist on `Proj Γ(U, A)`.** This is Tag 01NR's chart identification,
which is stated for the restriction along the chart, traded for the inverse image by
`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`. -/
public def chartTwistIso (A : SheafGradedAlgebra S) (n : ℤ) (U : S.affineOpens) :
    (Scheme.Modules.pullback ((relativeProj A).chart U.val U.property)).obj (relativeTwist A n) ≅
      twistingSheaf (A.grading U.val) n :=
  (chartTransposeData A n U).pullbackIso

section
variable (A)

/-- **The chart comparison of the glued twists, as a morphism of sheaves of modules on the
relative projective spectrum.** This is the adjoint transpose of the chart identification of Tag
01NR: a morphism from the `n`-th relative twist to the direct image along the chart over an affine
open `U` of the base of the absolute `n`-th twist on `Proj Γ(U, A)`. -/
public def chartTheta (n : ℤ) (U : S.affineOpens) :
    relativeTwist A n ⟶ (Scheme.Modules.pushforward ((relativeProj A).chart U.val U.property)).obj
      (twistingSheaf (A.grading U.val) n) := (chartTransposeData A n U).map

/-- **The chart comparison is the restriction unit followed by the direct image of the chart
identification**, with no trace of the inverse image left. -/
public theorem chartTheta_eq (n : ℤ) (U : S.affineOpens) :
    chartTheta A n U =
      (Scheme.Modules.restrictAdjunction ((relativeProj A).chart U.val U.property)).unit.app
          (relativeTwist A n) ≫
        (Scheme.Modules.pushforward ((relativeProj A).chart U.val U.property)).map
          ((GluedTwistAlgebra.twistDataOfGradedAlgebra A).chartData.chartIso U.val U.property
              n).hom := (chartTransposeData A n U).eq_unit

/-- The chart map is adjoint to the chart identification of the inverse image. -/
public theorem chartTheta_transpose (n : ℤ) (U : S.affineOpens) :
    chartTheta A n U = PushforwardCocycle.transpose ((relativeProj A).chart U.val U.property)
      (relativeTwist A n) (chartTwistIso A n U).hom := (chartTransposeData A n U).eq_transpose

end

/-! ### The two factorizations of the inclusion of a piece -/

variable (ψ : SheafGradedAlgebraHom A B)

/-- The inclusion of the piece of `U(ψ)` over an affine open `U` of the base. -/
public abbrev pieceIncl (U : S.affineOpens) :
    (chartImage ψ U).toScheme ⟶ ψ.relativeMapDomain.toScheme :=
  (relativeProj B).scheme.homOfLE (chartImage_le ψ U)

/-- The identification of the absolute domain of definition over an affine open `U` of the base
with the piece of `U(ψ)` over `U`, as the image of an open under the chart. -/
public abbrev chartDomainIso (U : S.affineOpens) :
    (mapDomain (A.grading U.val) (B.grading U.val) (ψ.sectionHom U.val)).toScheme ≅
      (chartImage ψ U).toScheme :=
  ((relativeProj B).chart U.val U.property).isoImage
    (mapDomain (A.grading U.val) (B.grading U.val) (ψ.sectionHom U.val))

/-- **The inclusion of the piece over `U` followed by `r_ψ`**, factored through the absolute
morphism of Tag 01MY and the chart of `Proj_S(A)` over `U`. This is the defining equation of
`r_ψ`. -/
public theorem pieceIncl_comp_relativeMapHom (U : S.affineOpens) :
    pieceIncl ψ U ≫ relativeMapHom ψ =
      (chartDomainIso ψ U).inv ≫
        mapHom (A.grading U.val) (B.grading U.val) (ψ.sectionHom U.val) ≫
          (relativeProj A).chart U.val U.property :=
  homOfLE_comp_relativeMapHom ψ U

/-- **The inclusion of the piece over `U` followed by the inclusion of `U(ψ)`**, factored through
the inclusion of the absolute domain of definition and the chart of `Proj_S(B)` over `U`. -/
public theorem pieceIncl_comp_ι (U : S.affineOpens) :
    pieceIncl ψ U ≫ ψ.relativeMapDomain.ι =
      (chartDomainIso ψ U).inv ≫
        (mapDomain (A.grading U.val) (B.grading U.val) (ψ.sectionHom U.val)).ι ≫
          (relativeProj B).chart U.val U.property := by
  rw [Scheme.homOfLE_ι, Scheme.Hom.isoImage_inv_ι]

/-! ### The affine-local comparison map -/

/-- **The source of `θ_n`, read over the piece over an affine open `U` of the base.** The inverse
image along the inclusion of the piece of the inverse image along `r_ψ` of the `n`-th relative
twist is the inverse image along an isomorphism of schemes of the source of Tag 01MY's comparison
map for `ψ_U`. -/
public def chartSourceIso (n : ℤ) (U : S.affineOpens) :
    (Scheme.Modules.pullback (pieceIncl ψ U)).obj
        ((Scheme.Modules.pullback (relativeMapHom ψ)).obj (relativeTwist A n)) ≅
      (Scheme.Modules.pullback (chartDomainIso ψ U).inv).obj
        ((Scheme.Modules.pullback
          (mapHom (A.grading U.val) (B.grading U.val) (ψ.sectionHom U.val))).obj
            (twistingSheaf (A.grading U.val) n)) :=
  (Scheme.Modules.pullbackComp (pieceIncl ψ U) (relativeMapHom ψ)).app (relativeTwist A n) ≪≫
    (Scheme.Modules.pullbackCongr (pieceIncl_comp_relativeMapHom ψ U)).app (relativeTwist A n) ≪≫
    ((Scheme.Modules.pullbackComp (chartDomainIso ψ U).inv
      (mapHom (A.grading U.val) (B.grading U.val) (ψ.sectionHom U.val) ≫
        (relativeProj A).chart U.val U.property)).app (relativeTwist A n)).symm ≪≫
    (Scheme.Modules.pullback (chartDomainIso ψ U).inv).mapIso
      (((Scheme.Modules.pullbackComp
          (mapHom (A.grading U.val) (B.grading U.val) (ψ.sectionHom U.val))
          ((relativeProj A).chart U.val U.property)).app (relativeTwist A n)).symm ≪≫
        (Scheme.Modules.pullback
          (mapHom (A.grading U.val) (B.grading U.val) (ψ.sectionHom U.val))).mapIso
            (chartTwistIso A n U))

/-- **The target of `θ_n`, read over the piece over an affine open `U` of the base.** The inverse
image along the inclusion of the piece of the inverse image along the inclusion of `U(ψ)` of the
`n`-th relative twist is the inverse image along an isomorphism of schemes of the target of Tag
01MY's comparison map for `ψ_U`. -/
public def chartTargetIso (n : ℤ) (U : S.affineOpens) :
    (Scheme.Modules.pullback (pieceIncl ψ U)).obj
        ((Scheme.Modules.pullback ψ.relativeMapDomain.ι).obj (relativeTwist B n)) ≅
      (Scheme.Modules.pullback (chartDomainIso ψ U).inv).obj
        ((Scheme.Modules.pullback
          (mapDomain (A.grading U.val) (B.grading U.val) (ψ.sectionHom U.val)).ι).obj
            (twistingSheaf (B.grading U.val) n)) :=
  (Scheme.Modules.pullbackComp (pieceIncl ψ U) ψ.relativeMapDomain.ι).app (relativeTwist B n) ≪≫
    (Scheme.Modules.pullbackCongr (pieceIncl_comp_ι ψ U)).app (relativeTwist B n) ≪≫
    ((Scheme.Modules.pullbackComp (chartDomainIso ψ U).inv
      ((mapDomain (A.grading U.val) (B.grading U.val) (ψ.sectionHom U.val)).ι ≫
        (relativeProj B).chart U.val U.property)).app (relativeTwist B n)).symm ≪≫
    (Scheme.Modules.pullback (chartDomainIso ψ U).inv).mapIso
      (((Scheme.Modules.pullbackComp
          (mapDomain (A.grading U.val) (B.grading U.val) (ψ.sectionHom U.val)).ι
          ((relativeProj B).chart U.val U.property)).app (relativeTwist B n)).symm ≪≫
        (Scheme.Modules.pullback
          (mapDomain (A.grading U.val) (B.grading U.val) (ψ.sectionHom U.val)).ι).mapIso
            (chartTwistIso B n U))

/-- **The affine-local comparison map on the `n`-th twist.** Over the piece of `U(ψ)` over an
affine open `U` of the base, Tag 01MY's comparison map `θ` for the induced homomorphism
`Γ(U, A) ⟶ Γ(U, B)` of graded rings of sections, conjugated by the identifications of the source
and the target. -/
public def relativeTwistChart (n : ℤ) (U : S.affineOpens) :
    (Scheme.Modules.pullback (pieceIncl ψ U)).obj
        ((Scheme.Modules.pullback (relativeMapHom ψ)).obj (relativeTwist A n)) ⟶
      (Scheme.Modules.pullback (pieceIncl ψ U)).obj
        ((Scheme.Modules.pullback ψ.relativeMapDomain.ι).obj (relativeTwist B n)) :=
  (chartSourceIso ψ n U).hom ≫
    (Scheme.Modules.pullback (chartDomainIso ψ U).inv).map
      (twistMap (A.grading U.val) (B.grading U.val) (ψ.sectionHom U.val) n) ≫
    (chartTargetIso ψ n U).inv

/-! ### Uniqueness -/

/-- The restriction of a morphism of sheaves of modules along an open immersion is its inverse
image, read through `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`. -/
public theorem restrictFunctor_map_eq_of_pullback_map_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] {M N : Y.Modules} {φ φ' : M ⟶ N}
    (h : (Scheme.Modules.pullback f).map φ = (Scheme.Modules.pullback f).map φ') :
    (Scheme.Modules.restrictFunctor f).map φ = (Scheme.Modules.restrictFunctor f).map φ' := by
  have e := Scheme.Modules.restrictFunctorIsoPullback f
  have hφ : (Scheme.Modules.restrictFunctor f).map φ ≫ e.hom.app N =
      e.hom.app M ≫ (Scheme.Modules.pullback f).map φ := e.hom.naturality φ
  have hφ' : (Scheme.Modules.restrictFunctor f).map φ' ≫ e.hom.app N =
      e.hom.app M ≫ (Scheme.Modules.pullback f).map φ' := e.hom.naturality φ'
  have : Mono (e.hom.app N) := (inferInstance : Mono (e.app N).hom)
  refine (cancel_mono (e.hom.app N)).mp (hφ.trans ?_)
  exact (congrArg (fun α => e.hom.app M ≫ α) h).trans hφ'.symm

/-- **Stacks Project, Tag 07ZG.** *The affine-local description determines the maps on twists.*

Two candidates for the `n`-th map on twists whose inverse image along the inclusion of the piece of
`U(ψ)` over every affine open of the base is the affine-local comparison map
`Stacks.AlgebraicGeometry.Tag07ZGTwist.relativeTwistChart` are equal.

The pieces cover `U(ψ)`, so a morphism of sheaves of modules on `U(ψ)` is determined by its
restrictions to them; this is that separation statement with the restrictions traded for inverse
images. -/
public theorem relativeTwistMap_unique (n : ℤ)
    {θ θ' : (Scheme.Modules.pullback (relativeMapHom ψ)).obj (relativeTwist A n) ⟶
      (Scheme.Modules.pullback ψ.relativeMapDomain.ι).obj (relativeTwist B n)}
    (hθ : ∀ U : S.affineOpens,
      (Scheme.Modules.pullback (pieceIncl ψ U)).map θ = relativeTwistChart ψ n U)
    (hθ' : ∀ U : S.affineOpens,
      (Scheme.Modules.pullback (pieceIncl ψ U)).map θ' = relativeTwistChart ψ n U) :
    θ = θ' :=
  Tag07ZGTwistLocality.twistMap_ext ψ (GluedTwistAlgebra.twistDataOfGradedAlgebra A)
    (GluedTwistAlgebra.twistDataOfGradedAlgebra B) n fun U =>
      restrictFunctor_map_eq_of_pullback_map_eq (pieceIncl ψ U)
        ((hθ U).trans (hθ' U).symm)

/-! ### Generic ingredients of the two-chart compatibility -/

section Generic

/-- **Two local isomorphisms which become the same after one further comparison agree.** The
further comparison is a linear equivalence on the sections over the open in question, hence
injective there. -/
public theorem agreeOn_of_isComposite {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {M N P : PresheafOfModules.{u} 𝒪} {W₀ W₁ W₂ : Opens X}
    (e₀ : TopCat.Sheaf.LocalModuleEquiv M N W₁) (e₀' : TopCat.Sheaf.LocalModuleEquiv M N W₂)
    (e₁ : TopCat.Sheaf.LocalModuleEquiv N P W₀) (e₂ : TopCat.Sheaf.LocalModuleEquiv M P W₀)
    (V : Opens X) (hV₀ : V ≤ W₀) (hV₁ : V ≤ W₁) (hV₂ : V ≤ W₂)
    (h : ChartTransRelativeProj.IsComposite e₀ e₁ e₂ V hV₀ hV₁)
    (h' : ChartTransRelativeProj.IsComposite e₀' e₁ e₂ V hV₀ hV₂) :
    ChartTransRelativeProj.AgreeOn e₀ e₀' V hV₁ hV₂ :=
  fun s => (e₁.app V hV₀).injective ((h s).trans (h' s).symm)

/-- The composition law for local isomorphisms, applied to a section: the predicate unfolded, at
the level of variables. -/
public theorem isComposite_apply {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {M N P : PresheafOfModules.{u} 𝒪} {W₀ W₁ : Opens X}
    {e₀ : TopCat.Sheaf.LocalModuleEquiv M N W₁} {e₁ : TopCat.Sheaf.LocalModuleEquiv N P W₀}
    {e₂ : TopCat.Sheaf.LocalModuleEquiv M P W₀} {V : Opens X} {hV₀ : V ≤ W₀} {hV₁ : V ≤ W₁}
    (hc : ChartTransRelativeProj.IsComposite e₀ e₁ e₂ V hV₀ hV₁) (s : M.obj (op V)) :
    e₁.app V hV₀ (e₀.app V hV₁ s) = e₂.app V hV₀ s :=
  hc s

variable {X Y : Scheme.{u}}

/-- The adjoint transpose of a morphism out of an inverse image is the hom-equivalence of the
inverse-image--direct-image adjunction. -/
public theorem transpose_eq_homEquiv (f : X ⟶ Y) (M : Y.Modules) {N : X.Modules}
    (ψ : (Scheme.Modules.pullback f).obj M ⟶ N) :
    PushforwardCocycle.transpose f M ψ =
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N ψ :=
  (Adjunction.homEquiv_unit _ _ _ _).symm

/-- **The adjoint transpose is injective.** It is a bijection, being the hom-equivalence of an
adjunction; this is the direction used to recover an identification of inverse images from the
equality of the transposes. -/
public theorem transpose_injective (f : X ⟶ Y) (M : Y.Modules) {N : X.Modules}
    {ψ ψ' : (Scheme.Modules.pullback f).obj M ⟶ N}
    (h : PushforwardCocycle.transpose f M ψ = PushforwardCocycle.transpose f M ψ') : ψ = ψ' :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N).injective
    (((transpose_eq_homEquiv f M ψ).symm.trans h).trans (transpose_eq_homEquiv f M ψ'))

/-- **A morphism of sheaves of modules is determined by its components over the opens inside a
given open, as soon as the restriction maps of its target to those opens are injective.** -/
public theorem hom_ext_of_resLE_injective {M Q : X.Modules} {W₀ : X.Opens}
    (hinj : ∀ V : X.Opens, Function.Injective
      (Q.val.resLE (inf_le_left : V ⊓ W₀ ≤ V)))
    {φ φ' : M ⟶ Q}
    (h : ∀ V : X.Opens, V ≤ W₀ → ∀ s : M.val.obj (op V),
      φ.val.app (op V) s = φ'.val.app (op V) s) :
    φ = φ' := by
  refine Scheme.Modules.hom_ext _ _ fun V => ConcreteCategory.hom_ext _ _ fun s => ?_
  refine hinj V ?_
  exact ((PresheafOfModules.app_resLE φ.val (inf_le_left : V ⊓ W₀ ≤ V) s).symm.trans
      (h (V ⊓ W₀) inf_le_right _)).trans
    (PresheafOfModules.app_resLE φ'.val (inf_le_left : V ⊓ W₀ ≤ V) s)

/-- **A restriction map of a direct image along a pair of opens with the same inverse image is
injective**: it is a restriction map of the module itself between two opens which are equal. -/
public theorem injective_pushforward_resLE (a : X ⟶ Y) (N : X.Modules) {V W : Y.Opens}
    (hWV : W ≤ V) (hpre : a ⁻¹ᵁ W = a ⁻¹ᵁ V) :
    Function.Injective
      (((Scheme.Modules.pushforward a).obj N).val.resLE hWV) := by
  have : IsIso (N.presheaf.map (homOfLE (a.preimage_mono hWV)).op) :=
    ChartTransRelativeProj.isIso_presheaf_map_of_eq N hpre _
  exact (ConcreteCategory.bijective_of_isIso
    (N.presheaf.map (homOfLE (a.preimage_mono hWV)).op)).1

end Generic

end Stacks.AlgebraicGeometry.Tag07ZGTwist

end
