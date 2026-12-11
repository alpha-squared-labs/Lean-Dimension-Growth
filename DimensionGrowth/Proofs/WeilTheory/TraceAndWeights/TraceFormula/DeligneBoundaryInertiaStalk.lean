/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictLocalNeighbourhoodLimit
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.FieldTheory.Galois.Infinite
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierGeometricDVR
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PuncturedDiscreteValuationSpectrum

/-! Weil II, §1.8. For represented coefficients the stalk of the ordinary
direct image is computed on the punctured strict localization itself. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped nonZeroDivisors
open DimensionGrowth.EtaleBaseChange DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X U : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
  (j : U ⟶ X) [IsAffineHom j] (V : Over U) [LocallyOfFinitePresentation V.hom]
local notation "P" => Scheme.pointSmallEtale s
local notation "F" => ((etaleBaseChange j ⋙ Scheme.Etale.forget U).op ⋙ yoneda.obj V)
local notation "D" => chartOverDiagram s ⋙ Over.pullback j
local notation "C" => (Over.pullback j).mapCone (chartOverCone s)

local instance (i : smallPointedChart s) : CompactSpace ((D).obj i).left :=
  inferInstanceAs (CompactSpace ((strictFibreDiagram s j).obj i))
local instance (i : smallPointedChart s) : QuasiSeparatedSpace ((D).obj i).left :=
  inferInstanceAs (QuasiSeparatedSpace ((strictFibreDiagram s j).obj i))
local instance {i k : smallPointedChart s} (f : i ⟶ k) : IsAffineHom ((D).map f).left :=
  strictFibre_affineMap s j f

/-- The stalk of the direct image of the representable functor of V over U
consists of its sections over U times the strict localization at s. For a
punctured curve the base on the right is the punctured strict trait. -/
def strictFibreRepresentedGerm :
    (P).presheafFiber.obj (F) ≅ (yoneda.obj V).obj (op (C).pt) := by
  let l := isColimitOfPreserves (yoneda.obj V) (isLimitOfPreserves (Over.pullback j) (chartOverIsLimit s)).op
  let t := (Functor.Final.isColimitWhiskerEquiv (chartInclusion s).op _).symm ((P).isColimitPresheafFiberCocone (F))
  exact t.coconePointUniqueUpToIso l

/-- On a section defined in an actual pointed affine étale neighbourhood,
the comparison is restriction along the projection of the strict localization. -/
theorem strictFibreRepresentedGerm_section (i : smallPointedChart s)
    (a : (D).obj i ⟶ V) :
    (strictFibreRepresentedGerm s j V).hom
      ((P).toPresheafFiber ((chartEtaleDiagram s).obj i) ((chartInclusion s).obj i).val (F) a) =
      (C).π.app i ≫ a := by
  let l := isColimitOfPreserves (yoneda.obj V) (isLimitOfPreserves (Over.pullback j) (chartOverIsLimit s)).op
  let t := (Functor.Final.isColimitWhiskerEquiv (chartInclusion s).op _).symm ((P).isColimitPresheafFiberCocone (F))
  exact ConcreteCategory.congr_hom (t.comp_coconePointUniqueUpToIso_hom l (op i)) a

/-- The punctured strict fibre over a dense affine open is nonempty.
Every pointed étale chart meets the dense open and the transition maps
between the affine fibres are affine. -/
theorem strictFibre_nonempty (dense : DenseRange j) : Nonempty (strictFibreCone s j).pt := by
  have stage (i : smallPointedChart s) : Nonempty ((strictFibreDiagram s j).obj i) := by
    let W := (chartEtaleDiagram s).obj i
    have : Etale W.hom := W.prop
    let lift : Spec (.of Ω) ⟶ W.left := ((chartInclusion s).obj i).val.left
    obtain ⟨u,w,hw⟩ := dense.exists_mem_open W.hom.isOpenMap.isOpen_range ⟨_, lift default, rfl⟩
    obtain ⟨z,_,_⟩ := Scheme.Pullback.exists_preimage_pullback w u hw
    exact ⟨z⟩
  exact Scheme.nonempty_of_isLimit (strictFibreDiagram s j) (strictFibreCone s j) (strictFibreIsLimit s j)

/-- The chosen geometric point lifts to the limit of its pointed affine
étale neighbourhoods as a morphism over the original scheme. -/
def strictLocalizationPoint : Over.mk s ⟶ (chartOverCone s).pt := by
  let p (i : smallPointedChart s) : Over.mk s ⟶ (chartOverDiagram s).obj i := ((chartInclusion s).obj i).val
  let z : Cone (chartOverDiagram s) :=
    { pt := Over.mk s
      π := { app := p
             naturality := fun i k f ↦ (Category.id_comp (p k)).trans ((chartInclusion s).map f).map_val.symm } }
  exact (chartOverIsLimit s).lift z

/-- For a geometric point with ordinary DVR local ring, the punctured
strict localization of a dense affine open in an integral scheme is the
spectrum of the fraction field of its geometric local ring. -/
theorem boundaryStrictFibre_isFractionField [IsIntegral X] [IsOpenImmersion j]
    [IsDiscreteValuationRing (X.presheaf.stalk (s default))]
    (dense : DenseRange j) (out : s default ∉ Set.range j) :
    ∃ e : (strictFibreCone s j).pt ≅ Spec (.of (FractionRing (etaleCartierRingGerm s))),
      e.hom ≫ Spec.algebraMap (etaleCartierRingGerm s) (FractionRing (etaleCartierRingGerm s)) =
        pullback.fst (chartOverCone s).pt.hom j := by
  let R := etaleCartierRingGerm s
  let g := (chartOverCone s).pt.hom
  obtain ⟨dom,dvr⟩ := etaleCartier_geometricDVR s
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let W := g ⁻¹ᵁ j.opensRange
  obtain ⟨z⟩ := strictFibre_nonempty s j dense
  let v := pullback.fst g j z
  have hv : v ∈ W := ⟨pullback.snd g j z, (congrArg (fun f ↦ f z) (pullback.condition (f := g) (g := j))).symm⟩
  have gen : (⟨⊥,Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ W :=
    ((PrimeSpectrum.le_iff_specializes _ v).mp (show (⊥ : Ideal R) ≤ v.asIdeal from bot_le)).mem_open W.isOpen hv
  have closed : IsLocalRing.closedPoint R ∉ W := by
    intro hc
    let t : Spec (.of Ω) ⟶ Spec R := (strictLocalizationPoint s).left
    have ht := (IsLocalRing.specializes_closedPoint (R := R) (t (default : Spec (.of Ω)))).mem_open W.isOpen hc
    have fac : t ≫ g = s := Over.w (strictLocalizationPoint s)
    apply out
    exact (congrArg (fun f ↦ f default ∈ Set.range j) fac).mp ht
  obtain ⟨e,he⟩ := exists_pullback_iso_spec_away_of_isDiscreteValuationRing R hπ j g gen closed
  have : IsFractionRing R (Localization.Away π) := isFractionRing_localizationAway_of_irreducible R hπ
  let a := IsLocalization.algEquiv R⁰ (FractionRing R) (Localization.Away π)
  let b := Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op
  refine ⟨pullbackSymmetry g j ≪≫ e ≪≫ b, ?_⟩
  have compat : b.hom ≫ Spec.algebraMap R (FractionRing R) = Spec.algebraMap R (Localization.Away π) := by
    change Spec.map (CommRingCat.ofHom a.toRingHom) ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext a.commutes))
  change ((pullbackSymmetry g j).hom ≫ e.hom ≫ b.hom) ≫ Spec.algebraMap R (FractionRing R) = pullback.fst g j
  rw [Category.assoc,Category.assoc,compat]
  exact (congrArg ((pullbackSymmetry g j).hom ≫ ·) he).trans (pullbackSymmetry_hom_comp_snd g j)

/-- At the boundary, the germs of a sheaf of modules represented as a set
by a finitely presented U-scheme are actual lifts of the punctured strict
trait to its representing scheme. -/
def representedBoundaryStalk {Λ : Type} [CommRing Λ]
    (F₀ : Sheaf U.smallEtaleTopology (ModuleCat.{0} Λ))
    (rep : F₀.obj ⋙ forget _ ≅ (Scheme.Etale.forget U).op ⋙ yoneda.obj V) :
    ↑((P).sheafFiber.obj ((push j Λ).obj F₀) : ModuleCat Λ) ≃ ((C).pt ⟶ V) :=
  (((P).presheafFiberCompIso (forget (ModuleCat Λ))).app ((push j Λ).obj F₀).obj).symm.toEquiv.trans
    (((P).presheafFiber.mapIso (Functor.isoWhiskerLeft (etaleBaseChange j).op rep)).toEquiv.trans
      (strictFibreRepresentedGerm s j V).toEquiv)

section Field
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
local notation "base" => Spec.algebraMap K L
local notation:max "act" σ:arg => Spec.map (CommRingCat.ofHom (AlgEquiv.toRingEquiv σ).toRingHom)
variable {Y : Scheme.{0}} (η : Spec (.of K) ⟶ Y) (T : Over Y)

/-- Lifts of a field-valued point through a scheme are precisely the
Galois-fixed lifts after any Galois field extension, including a separable
closure. The residue-field computation works for arbitrary scheme targets. -/
def galoisFixedPointLifts :
    (Over.mk η ⟶ T) ≃ {v : Over.mk (base ≫ η) ⟶ T // ∀ σ : Gal(L/K), (act σ) ≫ v.left = v.left} := by
  have : Flat (base) := HasRingHomProperty.Spec_iff.mpr (.of_isField (Field.toIsField K) _)
  have : Surjective (base) := ⟨Function.surjective_to_subsingleton _⟩
  have : Epi (base) := Flat.epi_of_flat_of_surjective (base)
  let extend (v : Over.mk η ⟶ T) : Over.mk (base ≫ η) ⟶ T :=
    Over.homMk ((base) ≫ v.left) ((Category.assoc ..).trans (congrArg ((base) ≫ ·) (Over.w v)))
  have over (σ : Gal(L/K)) : (act σ) ≫ (base) = (base) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext σ.commutes))
  let m (v : Over.mk η ⟶ T) : {v : Over.mk (base ≫ η) ⟶ T // ∀ σ : Gal(L/K), (act σ) ≫ v.left = v.left} :=
    ⟨extend v, fun σ ↦ (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v.left) (over σ))⟩
  refine Equiv.ofBijective m ⟨fun v w h ↦ Over.OverMorphism.ext ((cancel_epi (base)).mp
    (congrArg (fun z ↦ z.val.left) h)), ?_⟩
  rintro ⟨v,hv⟩
  obtain ⟨⟨y,a⟩,hy⟩ := (Scheme.SpecToEquivOfField L T.left).symm.surjective v.left
  simp only [Scheme.SpecToEquivOfField_symm_apply] at hy
  have fixed (σ : Gal(L/K)) : a ≫ CommRingCat.ofHom σ.toRingEquiv.toRingHom = a := by
    have eq : (Scheme.SpecToEquivOfField L T.left).symm ⟨y,a ≫ CommRingCat.ofHom σ.toRingEquiv.toRingHom⟩ =
        (Scheme.SpecToEquivOfField L T.left).symm ⟨y,a⟩ := by
      simpa only [Scheme.SpecToEquivOfField_symm_apply, Spec.map_comp, Category.assoc, hy] using hv σ
    exact eq_of_heq (Sigma.mk.inj_iff.mp ((Scheme.SpecToEquivOfField L T.left).symm.injective eq)).2
  have mem (t) : a.hom t ∈ Set.range (algebraMap K L) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (a.hom t)).mpr fun σ ↦ ConcreteCategory.congr_hom (fixed σ) t
  let r := algebraMap K L
  let sub := a.hom.codRestrict r.range mem
  let b := (RingEquiv.ofLeftInverse (Function.leftInverse_invFun r.injective)).symm.toRingHom.comp sub
  have eq : CommRingCat.ofHom b ≫ CommRingCat.ofHom r = a := by
    ext t
    exact congrArg Subtype.val ((RingEquiv.ofLeftInverse (Function.leftInverse_invFun r.injective)).apply_symm_apply (sub t))
  let u := Spec.map (CommRingCat.ofHom b) ≫ T.left.fromSpecResidueField y
  have fac : (base) ≫ u = v.left := by
    change Spec.map _ ≫ Spec.map _ ≫ _ = _
    rw [← Category.assoc, ← Spec.map_comp,eq,hy]
  have w : u ≫ T.hom = η := (cancel_epi (base)).mp ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ T.hom) fac).trans (Over.w v)))
  exact ⟨Over.homMk u w, Subtype.ext (Over.OverMorphism.ext fac)⟩

end Field

/-- The actual stalk at the missing point of the original integral curve,
with represented finite-level coefficients, identifies on underlying sets
with the lifts to the representing scheme fixed by local inertia. The
generic point is taken over the fraction field of the strict local ring. -/
theorem representedBoundaryStalk_inertia [IsIntegral X] [IsOpenImmersion j]
    [IsDiscreteValuationRing (X.presheaf.stalk (s default))]
    (dense : DenseRange j) (out : s default ∉ Set.range j)
    {Λ : Type} [CommRing Λ] (F₀ : Sheaf U.smallEtaleTopology (ModuleCat.{0} Λ))
    (rep : F₀.obj ⋙ forget _ ≅ (Scheme.Etale.forget U).op ⋙ yoneda.obj V) :
    letI := (etaleCartier_geometricDVR s).choose
    let K := FractionRing (etaleCartierRingGerm s)
    let L := SeparableClosure K
    ∃ η : Spec (.of K) ⟶ U, Nonempty
      (↑((P).sheafFiber.obj ((push j Λ).obj F₀) : ModuleCat Λ) ≃
        {v : Over.mk (Spec.algebraMap K L ≫ η) ⟶ V // ∀ σ : Gal(L/K),
          Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ v.left = v.left}) := by
  let := (etaleCartier_geometricDVR s).choose
  let K := FractionRing (etaleCartierRingGerm s)
  obtain ⟨e, _⟩ := boundaryStrictFibre_isFractionField s j dense out
  let η : Spec (.of K) ⟶ U := e.inv ≫ (C).pt.hom
  let over : (C).pt ≅ Over.mk η := Over.isoMk e (by change e.hom ≫ e.inv ≫ _ = _; simp)
  exact ⟨η, ⟨((representedBoundaryStalk s j V F₀ rep).trans (Iso.homCongr over (Iso.refl V))).trans
    (galoisFixedPointLifts (L := SeparableClosure K) η V)⟩⟩

end DimensionGrowth.Deligne
