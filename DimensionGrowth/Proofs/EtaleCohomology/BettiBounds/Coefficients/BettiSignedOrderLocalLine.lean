/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerGeometricFrobenius
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCompactDegreeZero

/-! The generator of the Kummer sign sheaf on the square-root cover is the
difference of the two lifts. It remains a basis over any coefficient ring. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical
namespace DimensionGrowth.KummerSign
open ArtinSchreierTwist EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sliceDense sliceSheafify sliceLocallyBijective
variable {A R : Type} [CommRing A] [CommRing R]
  (u : A) (et : Algebra.Etale A (KummerSign.Cover u)) (hu : IsUnit u) (two : IsUnit (2:A))
local notation "X" => KummerSign.siteObject u et
local notation "S" => Spec (CommRingCat.of A)
local notation "J" => (S).smallEtaleTopology
local notation "F" => signSheaf u et R
local notation "M" => ModuleCat.of R R
local notation "N" => signNorm u et R

def signCoverGenerator : (F).obj.obj (op (X)) :=
  let id := shrinkYonedaObjObjEquiv.{0}.symm (𝟙 (X))
  ((factorThruImage (N) ≫ toSheafify (J) (image (N))).app (op (X))) (ModuleCat.freeMk id)

theorem signCoverGenerator_toFree (Φ : (J).Point) (x : Φ.fiber.obj (X)) :
    signToFree u et R Φ (Φ.toPresheafFiber (X) x (F).obj (signCoverGenerator u et)) =
      ModuleCat.freeMk x - ModuleCat.freeMk (Φ.fiber.map (KummerSign.deck u et) x) := by
  let E := (freeFibre R (S) Φ).app (X)
  let P := Φ.presheafFiber (A := ModuleCat R)
  let : PreservesBinaryBiproducts P := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  let : P.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let I := image (N)
  let z := factorThruImage (N)
  let v := toSheafify (J) I
  let a := (Φ.presheafToSheafCompSheafFiberIso (ModuleCat R)).app I
  let δ := Φ.fiber.map (KummerSign.deck u et)
  let norm := 𝟙 ((ModuleCat.free R).obj _) - (ModuleCat.free R).map δ
  have square : P.map (z ≫ v) ≫ signToFree u et R Φ = E.hom ≫ norm := by
    change P.map (z ≫ v) ≫ a.hom ≫ P.map (image.ι (N)) ≫ E.hom = _
    rw [Functor.map_comp,Category.assoc]
    change P.map z ≫ a.inv ≫ a.hom ≫ _ = _
    rw [Iso.inv_hom_id_assoc,← Functor.map_comp_assoc,image.fac]
    simp only [signNorm,Functor.map_sub,norm,Preadditive.comp_sub,Preadditive.sub_comp]
    rw [P.map_id,Category.id_comp]
    exact congrArg₂ (· - ·) (Category.comp_id E.hom).symm ((freeFibre R (S) Φ).hom.naturality (KummerSign.deck u et))
  let id := shrinkYonedaObjObjEquiv.{0}.symm (𝟙 (X))
  have germ := ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality (z ≫ v) (X) x) (ModuleCat.freeMk id)
  change P.map (z ≫ v) (basisGerm R Φ (X) x) = Φ.toPresheafFiber (X) x (F).obj (signCoverGenerator u et) at germ
  rw [← germ]
  have eq := ConcreteCategory.congr_hom square (basisGerm R Φ (X) x)
  change _ = norm (E.hom (basisGerm R Φ (X) x)) at eq
  rw [show E.hom (basisGerm R Φ (X) x) = _ from freeFibre_basisGerm R Φ (X) x] at eq
  exact eq.trans (congrArg (ModuleCat.freeMk x - ·) (ModuleCat.free_map_apply δ x))

def signCoverSectionMap : (Functor.const (Over X)ᵒᵖ).obj M ⟶ ((F).over X).obj where
  app U := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ ((F).obj.map U.unop.hom.op (signCoverGenerator u et)))
  naturality {U V} j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change R at a
    change a • (F).obj.map V.unop.hom.op _ = (F).obj.map j.unop.left.op (a • (F).obj.map U.unop.hom.op _)
    erw [map_smul, ← Functor.map_comp_apply, ← op_comp, Over.w]


variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (f : A →+* Ω)
local notation "Φ" => Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))

include hu two in
private theorem signGenerator_coordinate (x : (Φ).fiber.obj (X)) :
    ∃ e : ((Φ).sheafFiber (A := ModuleCat.{0} R)).obj (F) ≃ₗ[R] R,
      e ((Φ).toPresheafFiber (X) x (F).obj (signCoverGenerator u et)) = 1 := by
  let P := ((Φ).sheafFiber (A := ModuleCat.{0} R)).obj (F)
  let z := (Φ).toPresheafFiber (X) x (F).obj (signCoverGenerator u et)
  let d := (Φ).fiber.map (KummerSign.deck u et)
  have ne : d x ≠ x := by
    intro h
    have eq := deck_root u et f x
    rw [h] at eq
    have nz : (liftRoot u et f x : Ω) ≠ 0 := fun he ↦ (hu.map f).ne_zero ((liftRoot u et f x).property.symm.trans (by rw [he]; simp))
    have two' : (2:Ω) ≠ 0 := by simpa only [map_ofNat] using (two.map f).ne_zero
    exact nz ((mul_eq_zero.mp (show (2:Ω)*(liftRoot u et f x : Ω)=0 by linear_combination eq)).resolve_left two')
  let coord : P →ₗ[R] R := (Finsupp.lapply x).comp (signToFree u et R (Φ)).hom
  have val : coord z = 1 := by
    change (Finsupp.lapply x : _ →ₗ[R] R) (signToFree u et R (Φ) ((Φ).toPresheafFiber (X) x (F).obj (signCoverGenerator u et))) = 1
    rw [signCoverGenerator_toFree]
    change (Finsupp.single x (1:R) - Finsupp.single (d x) 1 : _ →₀ R) x = 1
    simp [ne]
  let line := stalkLine u et f R hu two
  let c := coord (line.symm 1)
  have coeff (y : P) : coord y = line y * c := by
    change coord y = line y • coord (line.symm 1)
    rw [← coord.map_smul,← line.symm.map_smul,smul_eq_mul,mul_one,LinearEquiv.symm_apply_apply]
  have hc : IsUnit c := isUnit_iff_exists_inv'.mpr ⟨line z,(coeff z).symm.trans val⟩
  refine ⟨line.trans (LinearEquiv.smulOfUnit hc.unit),?_⟩
  change c * line z = 1
  rw [mul_comm,← coeff,val]

include hu two in
/-- On every induced point of the slice, the section map is an isomorphism. -/
theorem signCoverSectionMap_stalk (x : (Φ).fiber.obj (X)) : IsIso ((((Φ)).over x).presheafFiber.map (signCoverSectionMap (R:=R) u et)) := by
  let point := (Φ)
  let Ψ := point.over x
  let α := signCoverSectionMap (R:=R) u et
  let o : Ψ.presheafFiber.obj ((F).over X).obj ≅ point.presheafFiber.obj (F).obj := point.presheafFiberOverIso x (F).obj
  let c := Ψ.presheafFiberConstIso M
  obtain ⟨ev,gen⟩ := signGenerator_coordinate (R:=R) u et hu two f x
  let e : point.presheafFiber.obj (F).obj ≅ M := ev.toModuleIso
  let T := Over.mk (𝟙 X)
  let y : Ψ.fiber.obj T := ⟨x, (FunctorToTypes.mem_fromOverSubfunctor_iff _ _ _).mpr (by simp [T])⟩
  have id : c.inv ≫ Ψ.presheafFiber.map α ≫ o.hom ≫ e.hom = 𝟙 M := by
    have germ : Ψ.toPresheafFiber T y ((F).over X).obj ≫ o.hom ≫ e.hom =
        point.toPresheafFiber X x (F).obj ≫ e.hom := point.toPresheafFiber_presheafFiberOverIso_hom_assoc x (F).obj T y e.hom
    rw [show c.inv = _ from Ψ.presheafFiberConstIso_inv M T y, Ψ.toPresheafFiber_naturality_assoc, germ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change R at a
    change ev
      (point.toPresheafFiber X x (F).obj (a • (F).obj.map (𝟙 X).op (signCoverGenerator u et))) = a
    let z := signCoverGenerator (R:=R) u et
    have v : (F).obj.map (𝟙 X).op z = z := congrArg (fun j : (F).obj.obj (op X) ⟶ _ ↦ j z) ((F).obj.map_id (op X))
    let b := point.toPresheafFiber X x (F).obj
    exact (congrArg (fun w ↦ ev (b (a • w))) v).trans ((congrArg ev (b.hom.map_smul a z)).trans
      ((ev.map_smul a (b z)).trans ((congrArg (a * ·) (gen)).trans (mul_one a))))
  have comparison : Ψ.presheafFiber.map α = c.hom ≫ e.inv ≫ o.inv := by
    apply (cancel_epi c.inv).mp
    apply (cancel_mono (o.hom ≫ e.hom)).mp
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using id
  change IsIso (Ψ.presheafFiber.map α)
  rw [comparison]
  infer_instance


include hu two in
private theorem signCoverSectionMap_at (p : Spec (.of Ω) ⟶ (S))
    (x : (Scheme.pointSmallEtale p).fiber.obj (X)) :
    IsIso (((Scheme.pointSmallEtale p).over x).presheafFiber.map (signCoverSectionMap (R:=R) u et)) := by
  obtain ⟨g,rfl⟩ : ∃ g : A →+* Ω, Spec.map (CommRingCat.ofHom g) = p := ⟨(Spec.preimage p).hom,Spec.map_preimage p⟩
  exact signCoverSectionMap_stalk u et hu two g x

include hu two in
/-- The square-root cover trivializes the actual Kummer sign line even in
residual characteristic two, independently of the arithmetic base field. -/
theorem signSheaf_isLocallyLine [Nontrivial A] :
    (F).IsLocallyConstantIn (J) (fun W ↦ Nonempty (W ≅ (M))) := by
  let y (s : (S)) := (Scheme.SpecToEquivOfField (AlgebraicClosure ((S).residueField s)) (S)).invFun
    ⟨s,CommRingCat.ofHom (algebraMap ((S).residueField s) _)⟩
  have cons := Scheme.isConservative_pointSmallEtale y (by
    ext s
    simp only [Set.mem_iUnion,Set.mem_range,Set.mem_univ,iff_true]
    exact ⟨s,default,by simp [y,Scheme.SpecToEquivOfField]⟩)
  let α := signCoverSectionMap (R:=R) u et
  have good : ((J).over (X)).W α := by
    apply ((cons.over (X)).W_iff _).mpr
    rintro ⟨_,⟨⟨⟨_,⟨s⟩⟩,x⟩⟩⟩
    exact signCoverSectionMap_at u et hu two (y s) x
  have : IsIso ((presheafToSheaf _ _).map α) := (GrothendieckTopology.W_iff _ _).mp good
  let tr := asIso ((presheafToSheaf _ _).map α) ≪≫ asIso ((sheafificationAdjunction _ _).counit.app ((F).over (X)))
  let T := baseObject (S)
  have ht : IsTerminal T := IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ g ↦ eq_toBase g)
  apply ((F).isLocallyConstantIn_iff_of_isTerminal _ ht).mpr
  apply (covering_iff _).mpr
  intro s
  let b := (cover_finiteEtale u hu two).2.some
  let : Module.Free A (KummerSign.Cover u) := Module.Free.of_basis b
  let : Module.Finite A (KummerSign.Cover u) := Module.Finite.of_basis b
  obtain ⟨t,ht⟩ := Algebra.IsIntegral.comap_surjective A (KummerSign.Cover u) s
  exact ⟨(X),toBase (X),t,((F).locallyConstantSieve_apply _ _).mpr
    ⟨(M),⟨Iso.refl _⟩,⟨tr.symm ≪≫ restrictConstant (X) (M)⟩⟩,ht⟩

end DimensionGrowth.KummerSign
