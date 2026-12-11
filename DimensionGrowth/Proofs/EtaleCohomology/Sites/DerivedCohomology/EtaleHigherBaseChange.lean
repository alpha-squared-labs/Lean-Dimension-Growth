/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyCycles
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant
public import Mathlib.CategoryTheory.Adjunction.Mates
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.Algebra.Homology.Single.Kernel
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-! Étale base change in the square of a geometric fibre (SGA 4 XII, §4).
The comparison is constructed on the same higher direct images used for
specialization. Exact inverse image carries a resolution to a resolution;
injectivity is needed only in the target of its comparison map. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleBaseChange
set_option quotPrecheck false
variable {C : Type*} [Category* C] [Abelian C]

/-- Lift a quasi-isomorphic coaugmentation into an injective resolution.
This is the resolution comparison of SGA 4 XII, §4; the recursion uses
the exactness of the source and the injectivity of the target. -/
private def resolutionLift {A : C} {K : CochainComplex C ℕ}
    (ι : (CochainComplex.single₀ C).obj A ⟶ K) [QuasiIso ι] (I : InjectiveResolution A) :
    K ⟶ I.cocomplex := by
  let f := Injective.factorThru (I.ι.f 0) (ι.f 0)
  let ex := CochainComplex.exact_f_zero_of_quasiIsoAt ι
  have w : ι.f 0 ≫ f = I.ι.f 0 := Injective.comp_factorThru _ _
  let g := ex.descToInjective (f ≫ I.cocomplex.d 0 1)
    (by dsimp; rw [← Category.assoc,w,I.ι_f_zero_comp_complex_d])
  exact CochainComplex.mkHom _ _ f g (ex.comp_descToInjective _ _) fun n ⟨_,g',w'⟩ ↦
    let en := CochainComplex.exact_succ_of_quasiIsoAt ι n
    ⟨en.descToInjective (g' ≫ I.cocomplex.d (n+1) (n+2)) (by simp [reassoc_of% w']),
      en.comp_descToInjective _ _⟩

private theorem resolutionLift_zero {A : C} {K : CochainComplex C ℕ}
    (ι : (CochainComplex.single₀ C).obj A ⟶ K) [QuasiIso ι] (I : InjectiveResolution A) :
    ι.f 0 ≫ (resolutionLift ι I).f 0 = I.ι.f 0 := Injective.comp_factorThru _ _

private theorem augmentation_comp_lift {A : C} {K : CochainComplex C ℕ}
    (ι : (CochainComplex.single₀ C).obj A ⟶ K) [QuasiIso ι] (I : InjectiveResolution A) :
    ι ≫ resolutionLift ι I = I.ι := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  cases n with
  | zero => exact resolutionLift_zero _ _
  | succ n => exact (isZero_single_obj_X _ _ _ _ (by simp)).eq_of_src _ _

private theorem lift_quasiIso {A : C} {K : CochainComplex C ℕ}
    (ι : (CochainComplex.single₀ C).obj A ⟶ K) [QuasiIso ι] (I : InjectiveResolution A) :
    QuasiIso (resolutionLift ι I) := by
  have : QuasiIso (ι ≫ resolutionLift ι I) := by rw [augmentation_comp_lift]; infer_instance
  exact (quasiIso_iff_comp_left ι _).mp inferInstance

/-- Agreement after coaugmentation determines the lift up to homotopy.
Extending to integer degrees lets us use the K-injectivity of the target. -/
private def resolutionHomotopy {A B : C} {K : CochainComplex C ℕ}
    (ι : (CochainComplex.single₀ C).obj A ⟶ K) [QuasiIso ι] (I : InjectiveResolution B)
    (u v : K ⟶ I.cocomplex) (agree : ι ≫ u = ι ≫ v) : Homotopy u v := by
  letI := HasDerivedCategory.standard C
  let e := ComplexShape.embeddingUpNat
  have eq : DerivedCategory.Q.map (extendMap u e) = DerivedCategory.Q.map (extendMap v e) := by
    rw [← cancel_epi (DerivedCategory.Q.map (extendMap ι e)),← Functor.map_comp,← Functor.map_comp,
      ← extendMap_comp,← extendMap_comp,agree]
  apply Homotopy.ofExtend (e := e)
  apply HomotopyCategory.homotopyOfEq
  apply (CochainComplex.IsKInjective.Qh_map_bijective _ (I.cocomplex.extend e)).injective
  rw [← cancel_mono ((DerivedCategory.quotientCompQhIso C).hom.app _),
    DerivedCategory.quotientCompQhIso_hom_naturality,
    DerivedCategory.quotientCompQhIso_hom_naturality,eq]

/-- No choice of lift of the coaugmentation affects the induced map in
any degree after applying the direct image. -/
theorem lift_independent {A B : C} {K : CochainComplex C ℕ}
    (ι : (CochainComplex.single₀ C).obj A ⟶ K) [QuasiIso ι] (I : InjectiveResolution B)
    {D : Type*} [Category* D] [Abelian D] (P : C ⥤ D) [P.Additive]
    (u v : K ⟶ I.cocomplex) (agree : ι ≫ u = ι ≫ v) (q : ℕ) :
    homologyMap ((P.mapHomologicalComplex _).map u) q = homologyMap ((P.mapHomologicalComplex _).map v) q :=
  (P.mapHomotopy (resolutionHomotopy ι I u v agree)).homologyMap_eq q

namespace DerivedComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {D C' D' : Type*} [Category* D] [Abelian D] [Category* C'] [Abelian C']
  [Category* D'] [Abelian D'] [EnoughInjectives C] [EnoughInjectives C']
  (T : C ⥤ D) (V : D ⥤ D') (U : C ⥤ C') (B : C' ⥤ D')
  [T.Additive] [V.Additive] [U.Additive] [B.Additive] [V.PreservesHomology] [U.PreservesHomology]
  (η : T ⋙ V ⟶ U ⋙ B)

variable (F : C)
private abbrev res := InjectiveResolution.of F
private abbrev res' := InjectiveResolution.of (U.obj F)

private def augmentation : (CochainComplex.single₀ _).obj (U.obj F) ⟶
    (U.mapHomologicalComplex _).obj (res F).cocomplex :=
  (singleMapHomologicalComplex U _ _).inv.app _ ≫ (U.mapHomologicalComplex _).map (res F).ι

private instance : QuasiIso (augmentation U F) := by
  dsimp [augmentation]
  infer_instance

private def pulledHomology (q : ℕ) :
    V.obj ((T.rightDerived q).obj F) ≅
      (((T ⋙ V).mapHomologicalComplex _).obj (res F).cocomplex).homology q := by
  let K := (T.mapHomologicalComplex _).obj (res F).cocomplex
  exact V.mapIso ((res F).isoRightDerivedObj T q) ≪≫ ((K.sc q).mapHomologyIso V).symm

private def complexComparison :
    ((T ⋙ V).mapHomologicalComplex _).obj (res F).cocomplex ⟶
      (B.mapHomologicalComplex _).obj (res' U F).cocomplex :=
  (η.mapHomologicalComplex (.up ℕ)).app (res F).cocomplex ≫
    (B.mapHomologicalComplex _).map (resolutionLift (augmentation U F) (res' U F))

/-- The base change morphism in degree q, obtained by taking cohomology
of the comparison of resolutions. -/
private def higher (q : ℕ) :
    V.obj ((T.rightDerived q).obj F) ⟶ (B.rightDerived q).obj (U.obj F) :=
  (pulledHomology T V F q).hom ≫ homologyMap (complexComparison T V U B η F) q ≫
    ((res' U F).isoRightDerivedObj B q).inv

private abbrev cyclesIn {D : Type*} [Category* D] [Abelian D] (K : CochainComplex D ℕ) :
    K.homology 0 ⟶ K.X 0 := K.isoHomologyπ₀.inv ≫ K.iCycles 0

private theorem cyclesIn_naturality {D : Type*} [Category* D] [Abelian D] {K L : CochainComplex D ℕ}
    (u : K ⟶ L) : homologyMap u 0 ≫ cyclesIn L = cyclesIn K ≫ u.f 0 := by
  simp [cyclesIn,Category.assoc]

private theorem map_cyclesIn (V : D ⥤ D') [V.Additive] [V.PreservesHomology] (K : CochainComplex D ℕ) :
    ((K.sc 0).mapHomologyIso V).inv ≫ cyclesIn ((V.mapHomologicalComplex _).obj K) = V.map (cyclesIn K) := by
  let A : CochainComplex D' ℕ := (V.mapHomologicalComplex _).obj K
  apply (cancel_epi (V.map (K.homologyπ 0))).mp
  have w := (K.sc 0).map_homologyπ_comp_mapHomologyIso_inv V
  change V.map (K.homologyπ 0) ≫ ((K.sc 0).mapHomologyIso V).inv = ((K.sc 0).mapCyclesIso V).inv ≫ A.homologyπ 0 at w
  rw [← Category.assoc,w,Category.assoc]
  change _ ≫ A.isoHomologyπ₀.hom ≫ A.isoHomologyπ₀.inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc,← V.map_comp]
  change _ = V.map (K.isoHomologyπ₀.hom ≫ K.isoHomologyπ₀.inv ≫ _)
  rw [Iso.hom_inv_id_assoc]
  exact (K.sc 0).mapCyclesIso_inv_comp_iCycles V

private theorem derivedZero_toTerm (T : C ⥤ D) [T.Additive] (F : C) (I : InjectiveResolution F) :
    T.toRightDerivedZero.app F ≫ (I.isoRightDerivedObj T 0).hom ≫ cyclesIn ((T.mapHomologicalComplex _).obj I.cocomplex) =
      T.map (I.ι.f 0) := by
  rw [I.toRightDerivedZero_eq T]
  simp only [Category.assoc,Iso.inv_hom_id_assoc,cyclesIn,Iso.hom_inv_id_assoc,
    InjectiveResolution.toRightDerivedZero'_comp_iCycles]

private theorem higher_zero_unit :
    V.map (T.toRightDerivedZero.app F) ≫ higher T V U B η F 0 =
      η.app F ≫ B.toRightDerivedZero.app (U.obj F) := by
  let I := res F
  let J := res' U F
  let K := (T.mapHomologicalComplex _).obj I.cocomplex
  let L := (B.mapHomologicalComplex _).obj J.cocomplex
  let m := complexComparison T V U B η F
  let e := J.isoRightDerivedObj B 0
  apply (cancel_mono (e.hom ≫ cyclesIn L)).mp
  simp only [higher,pulledHomology,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,Category.assoc]
  change V.map (T.toRightDerivedZero.app F) ≫ V.map ((I.isoRightDerivedObj T 0).hom) ≫
    ((K.sc 0).mapHomologyIso V).inv ≫ homologyMap m 0 ≫ e.inv ≫ e.hom ≫ cyclesIn L =
    η.app F ≫ B.toRightDerivedZero.app (U.obj F) ≫ e.hom ≫ cyclesIn L
  rw [Iso.inv_hom_id_assoc,cyclesIn_naturality,derivedZero_toTerm]
  let c := ((K.sc 0).mapHomologyIso V).inv
  change _ ≫ _ ≫ c ≫ cyclesIn ((V.mapHomologicalComplex _).obj K) ≫ m.f 0 = _
  rw [← Category.assoc c, map_cyclesIn V K]
  rw [← Category.assoc (V.map ((I.isoRightDerivedObj T 0).hom)), ← V.map_comp,
      ← Category.assoc, ← V.map_comp, derivedZero_toTerm]
  have nat := η.naturality (I.ι.f 0)
  let u := resolutionLift (augmentation U F) J
  have overU : U.map (I.ι.f 0) ≫ u.f 0 = J.ι.f 0 := by
    have z := resolutionLift_zero (augmentation U F) J
    simpa [I, u, augmentation] using z
  change (T ⋙ V).map (I.ι.f 0) ≫ η.app (I.cocomplex.X 0) ≫ B.map (u.f 0) = _
  rw [← Category.assoc,nat,Category.assoc,Functor.comp_map,← B.map_comp,overU]
  rfl

omit [V.PreservesHomology] in
private theorem complexComparison_quasiIso [B.PreservesHomology]
    (baseChange : ∀ n, IsIso (η.app ((res F).cocomplex.X n))) :
    QuasiIso (complexComparison T V U B η F) := by
  let α := (η.mapHomologicalComplex (.up ℕ)).app (res F).cocomplex
  have : ∀ n, IsIso (α.f n) := baseChange
  have : IsIso α := HomologicalComplex.Hom.isIso_of_components α
  let u := resolutionLift (augmentation U F) (res' U F)
  have : QuasiIso u := lift_quasiIso _ _
  exact inferInstanceAs (QuasiIso (α ≫ (B.mapHomologicalComplex _).map u))

/-- If direct image on the base-changed space is exact, degreewise
ordinary base change on the resolving sheaves suffices in every degree. -/
private theorem higher_isIso_of_exact_push (q : ℕ) [B.PreservesHomology]
    (baseChange : ∀ n, IsIso (η.app ((InjectiveResolution.of F).cocomplex.X n))) :
    IsIso (higher T V U B η F q) := by
  have := complexComparison_quasiIso T V U B η F baseChange
  unfold higher
  infer_instance

/-- Resolution comparisons for a coefficient morphism commute after direct
image and passage to cohomology. This holds even when inverse image of
an injective sheaf need not remain injective. -/
private theorem lift_natural {G : C} (h : F ⟶ G) (q : ℕ) :
    let i := InjectiveResolution.desc h (res G) (res F)
    let j := InjectiveResolution.desc (U.map h) (res' U G) (res' U F)
    let u := resolutionLift (augmentation U F) (res' U F)
    let v := resolutionLift (augmentation U G) (res' U G)
    homologyMap ((B.mapHomologicalComplex _).map ((U.mapHomologicalComplex _).map i ≫ v)) q =
      homologyMap ((B.mapHomologicalComplex _).map (u ≫ j)) q := by
  dsimp only
  apply lift_independent (augmentation U F) (res' U G)
  let m := InjectiveResolution.desc h (res G) (res F)
  have w : augmentation U F ≫ (U.mapHomologicalComplex _).map m =
      (CochainComplex.single₀ _).map (U.map h) ≫ augmentation U G := by
    dsimp only [augmentation]
    rw [Category.assoc,← Functor.map_comp,InjectiveResolution.desc_commutes,
      Functor.map_comp]
    exact ((singleMapHomologicalComplex U _ _).inv.naturality_assoc h _).symm
  rw [← Category.assoc,w,Category.assoc,augmentation_comp_lift,
    ← Category.assoc (augmentation U F),augmentation_comp_lift,InjectiveResolution.desc_commutes]

/-- The base change maps in degree q form a natural transformation in F. -/
private def higherNat (q : ℕ) : T.rightDerived q ⋙ V ⟶ U ⋙ B.rightDerived q where
  app := fun F ↦ higher T V U B η F q
  naturality := by
    intro F G h
    let P := T
    let i := InjectiveResolution.desc h (res G) (res F)
    let j := InjectiveResolution.desc (U.map h) (res' U G) (res' U F)
    let α := η.mapHomologicalComplex (.up ℕ)
    let ic := (P.mapHomologicalComplex _).map i
    let kc := (V.mapHomologicalComplex _).map ic
    let jc := (B.mapHomologicalComplex _).map j
    let β := fun (E : C) ↦ α.app (res E).cocomplex ≫
      (B.mapHomologicalComplex _).map (resolutionLift (augmentation U E) (res' U E))
    let K := fun (E : C) ↦ (P.mapHomologicalComplex _).obj (res E).cocomplex
    have first := InjectiveResolution.isoRightDerivedObj_hom_naturality h (res F) (res G) i
      (InjectiveResolution.desc_commutes_zero ..) P q
    have h1 : CommSq (V.map ((P.rightDerived q).map h)) (V.map ((res F).isoRightDerivedObj P q).hom)
        (V.map ((res G).isoRightDerivedObj P q).hom) (V.map (homologyMap ic q)) :=
      ⟨by rw [← V.map_comp,← V.map_comp]; exact congrArg V.map first⟩
    have h2 : CommSq (V.map (homologyMap ic q)) (((K F).sc q).mapHomologyIso V).inv
        (((K G).sc q).mapHomologyIso V).inv (homologyMap kc q) :=
      ⟨ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor _ _ q).map ic) V⟩
    have sq : kc ≫ α.app (res G).cocomplex =
        α.app (res F).cocomplex ≫ (B.mapHomologicalComplex _).map ((U.mapHomologicalComplex _).map i) :=
      α.naturality i
    have middle := lift_natural U B F h q
    have h3 : CommSq (homologyMap kc q) (homologyMap (β F) q) (homologyMap (β G) q) (homologyMap jc q) := by
      constructor
      dsimp only [β]
      rw [← homologyMap_comp, ← Category.assoc, sq, Category.assoc, ← Functor.map_comp, homologyMap_comp,
        ← homologyMap_comp (α.app _ ≫ _) jc, Category.assoc, ← Functor.map_comp, homologyMap_comp]
      exact congrArg (homologyMap (α.app _) q ≫ ·) middle
    have h4 : CommSq (homologyMap jc q) ((res' U F).isoRightDerivedObj B q).inv
        ((res' U G).isoRightDerivedObj B q).inv ((B.rightDerived q).map (U.map h)) :=
      ⟨(InjectiveResolution.isoRightDerivedObj_inv_naturality (U.map h) (res' U F) (res' U G) j
        (InjectiveResolution.desc_commutes_zero ..) B q).symm⟩
    simpa only [higher, pulledHomology, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      Functor.comp_map, Category.assoc, P, K, β, α, complexComparison, Functor.comp_obj] using (h1.vert_comp (h2.vert_comp (h3.vert_comp h4))).w

/-- An ordinary comparison isomorphism induces one on derived functors
when the target functor preserves the comparison from each pulled-back
injective resolution to a resolution by injectives. -/
@[no_expose] def isoOfAcyclicResolutions (e : T ⋙ V ≅ U ⋙ B)
    (compare : ∀ (A : C) (I : InjectiveResolution A) (J : InjectiveResolution (U.obj A))
      (u : (U.mapHomologicalComplex _).obj I.cocomplex ⟶ J.cocomplex) [QuasiIso u],
      QuasiIso ((B.mapHomologicalComplex _).map u)) (q : ℕ) :
    T.rightDerived q ⋙ V ≅ U ⋙ B.rightDerived q := by
  let t := higherNat T V U B e.hom q
  have (A : C) : IsIso (t.app A) := by
    let u := resolutionLift (augmentation U A) (res' U A)
    have : QuasiIso u := lift_quasiIso _ _
    have : QuasiIso ((B.mapHomologicalComplex _).map u) := compare A (res A) (res' U A) u
    let α := (e.hom.mapHomologicalComplex (.up ℕ)).app (res A).cocomplex
    have (n : ℕ) : IsIso (α.f n) := inferInstanceAs (IsIso (e.hom.app ((res A).cocomplex.X n)))
    have : IsIso α := HomologicalComplex.Hom.isIso_of_components α
    have : QuasiIso (complexComparison T V U B e.hom A) :=
      inferInstanceAs (QuasiIso (α ≫ (B.mapHomologicalComplex _).map u))
    change IsIso (higher T V U B e.hom A q)
    unfold higher
    infer_instance
  exact NatIso.ofComponents (fun A ↦ asIso (t.app A)) (fun h ↦ t.naturality h)

end DerivedComparison

variable {R : Type} [CommRing R] {X Y X' Y' : Scheme.{0}}
  (f : X ⟶ Y) (g : Y' ⟶ Y) (a : X' ⟶ X) (b : X' ⟶ Y') (comm : a ≫ f = b ≫ g)
local notation "M" => ModuleCat.{0} R
local notation:max "pb" e:arg => arithmeticPullback e (ModuleCat.{0} R)
/-- Direct image on the small étale sites with the chosen coefficients. -/
abbrev push {V W : Scheme.{0}} (e : V ⟶ W) (R : Type) [CommRing R] :=
  (etaleBaseChange e).sheafPushforwardContinuous (ModuleCat.{0} R) W.smallEtaleTopology V.smallEtaleTopology
local notation:max "pf" e:arg => push e R

/-- The ordinary base change map g* f_* ⟶ b_* a* is the mate of
the canonical isomorphism of inverse images. -/
def comparison : pf f ⋙ pb g ⟶ pb a ⋙ pf b :=
  mateEquiv ((etaleBaseChange f).sheafAdjunctionContinuous M _ _)
    ((etaleBaseChange b).sheafAdjunctionContinuous M _ _)
    (arithmeticPullbackSquare M f g a b comm).inv


variable (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))

/-- Base change on higher direct images is natural in the coefficient sheaf. -/
@[no_expose] def higherNat (q : ℕ) : (pf f).rightDerived q ⋙ pb g ⟶ pb a ⋙ (pf b).rightDerived q := by
  have := EtaleNearbyCycles.pullback_finiteLimits (R:=R) g
  have := EtaleNearbyCycles.pullback_finiteLimits (R:=R) a
  exact DerivedComparison.higherNat (pf f) (pb g) (pb a) (pf b) (comparison f g a b comm) q

/-- The SGA 4 XII, 4.2 morphism at the given coefficient sheaf. -/
def higher (q : ℕ) :
    (pb g).obj (((pf f).rightDerived q).obj F) ⟶ ((pf b).rightDerived q).obj ((pb a).obj F) :=
  (higherNat f g a b comm q).app F

/-- In degree zero the comparison of resolutions agrees with the ordinary
adjunction mate through the canonical maps to the zeroth right derived functors. -/
theorem higher_zero_unit :
    (pb g).map ((pf f).toRightDerivedZero.app F) ≫ higher f g a b comm F 0 =
      (comparison f g a b comm).app F ≫ (pf b).toRightDerivedZero.app ((pb a).obj F) := by
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) g
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) a
  exact DerivedComparison.higher_zero_unit (pf f) (pb g) (pb a) (pf b) (comparison f g a b comm) F

/-- When the base-changed direct image is exact, it suffices to check the
ordinary base change maps on the resolving sheaves. -/
theorem higher_isIso_of_exact_push (q : ℕ) [(pf b).PreservesHomology]
    (baseChange : ∀ n, IsIso ((comparison (R:=R) f g a b comm).app ((InjectiveResolution.of F).cocomplex.X n))) :
    IsIso (higher f g a b comm F q) := by
  have := EtaleNearbyCycles.pullback_finiteLimits (R:=R) g
  have := EtaleNearbyCycles.pullback_finiteLimits (R:=R) a
  exact DerivedComparison.higher_isIso_of_exact_push (pf f) (pb g) (pb a) (pf b)
    (comparison f g a b comm) F q baseChange

end DimensionGrowth.EtaleBaseChange
