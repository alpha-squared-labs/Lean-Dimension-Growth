/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzLocalRowDescent
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzCyclicMonodromyDegree
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzCyclicMonodromyCover
import TauCeti.CategoryTheory.Sites.Point.Category
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GeometricPointStalkMap

/-! Restriction of the absolute generic-point action to a translated
trait and a rational lift of the associated regular cover. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
open AffineEtaleStalk EtaleSpecialization EtaleCompactSections EllipticArtinSchreier DimensionGrowth.Fourier
attribute [local instance 2000] IrreducibleSpace.connectedSpace
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- Compare the two small étale stalk actions along an embedding of
algebraically closed coefficient fields over the affine chart. -/
theorem stalkAction_fixed_of_extension {A R F L V W : Type} [CommRing A] [Ring R]
    [Field F] [Field L] [Field V] [Field W] [Algebra F V] [Algebra L W] [IsAlgClosed V] [IsAlgClosed W]
    (a : A →+* F) (b : A →+* L) (i : V →+* W)
    (coordinate : i.comp ((algebraMap F V).comp a) = (algebraMap L W).comp b)
    (τ : Gal(V/F)) (γ : Gal(W/L)) (square : γ.toRingHom.comp i = i.comp τ.toRingHom)
    (T : Sheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} R))
    (fixed : stalkAction b T γ = 1) : stalkAction a T τ = 1 := by
  let p : GeometricPoint (Spec (.of A)) := ⟨V,Spec.map (CommRingCat.ofHom ((algebraMap F V).comp a))⟩
  let q : GeometricPoint (Spec (.of A)) := ⟨W,Spec.map (CommRingCat.ofHom ((algebraMap L W).comp b))⟩
  let t : GeometricPoint.Hom q p := ⟨Spec.map (CommRingCat.ofHom i),by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg (fun f : A →+* W ↦ Spec.map (CommRingCat.ofHom f)) coordinate⟩
  let d := smallEtalePointHom _ t
  have : IsIso d := smallEtalePointHom_isIso _ t
  have compose : pointMap b γ ≫ d = d ≫ pointMap a τ := by
    apply GrothendieckTopology.Point.hom_ext
    ext U y
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ Spec.map (CommRingCat.ofHom i) ≫ y.left =
      Spec.map (CommRingCat.ofHom i) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ y.left
    rw [← Category.assoc,← Spec.map_comp,← Category.assoc,← Spec.map_comp]
    exact congrArg (fun f : V →+* W ↦ Spec.map (CommRingCat.ofHom f) ≫ y.left) square
  have eq := congrArg (fun s ↦ (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} R) s).app T) compose
  simp only [GrothendieckTopology.Point.Hom.sheafFiber_comp,NatTrans.comp_app] at eq
  have loc : (pointMap b γ).sheafFiber.app T = 𝟙 _ := ModuleCat.hom_ext fixed
  rw [loc,Category.comp_id] at eq
  have id : (pointMap a τ).sheafFiber.app T = 𝟙 _ :=
    (cancel_mono (d.sheafFiber.app T)).mp (eq.symm.trans (Category.id_comp _).symm)
  exact congrArg ModuleCat.Hom.hom id

section Row
variable {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of (Polynomial K))) [IsProper f]
local notation "F" => RatFunc K
local notation "V" => AlgebraicClosure (F)
local notation "W" => AlgebraicClosure L
local notation "D" => (properLine_towerPrincipalLisse f 2).choose
local notation "j" => (parameterCompactification K (D)).j
local notation "pt" => curveGeometricGenericPoint K (j)
local instance : IsDomain (Localization.Away (D)) := Localization.Away.isDomain (properLine_towerPrincipalLisse f 2).choose_spec.1
open scoped IntermediateField

/-- A row fixed under the completed local field has a rational point on
the regular monodromy cover over that very field. -/
theorem regularCover_genericLift_of_fixed (b : Polynomial K →+* L) (inj : Function.Injective b)
    (m q : ℕ) (Y : FiniteEtaleOver (parameterOpen (D)))
    (e : (finiteEtaleFiberFunctor (pt)).obj Y ≃ Gal(cyclicRowMonodromyField f m q / (F)))
    (act : ∀ (σ : GeometricGroup K) y, e (curveGenericMonodromy K (j) σ • y) =
      AlgEquiv.restrictNormalHom (cyclicRowMonodromyField f m q) σ * e y)
    (fixRow : ∀ γ : Gal((W)/L), stalkAction b ((directImageTower 2 f q).obj (op m)) γ = 1) :
    ∃ w : Spec (.of L) ⟶ Y.left, w ≫ Y.hom ≫ (j) = Spec.map (CommRingCat.ofHom b) ≫ parameterLineChart K := by
  let k₀ : (F) →+* L := IsFractionRing.lift inj
  let : Algebra (F) L := k₀.toAlgebra
  let i : (V) →ₐ[(F)] (W) := IsAlgClosed.lift
  let : Algebra (V) (W) := i.toRingHom.toAlgebra
  let : IsScalarTower (F) (V) (W) := .of_algebraMap_eq (fun v ↦ (i.commutes v).symm)
  let η := puncturedLineGenericPoint K (j)
  let u := Spec.map (CommRingCat.ofHom k₀) ≫ η
  let y := e.symm 1
  let ℓ := Spec.map (CommRingCat.ofHom i.toRingHom)
  have compat : ℓ ≫ (pt).hom = Spec.map (CommRingCat.ofHom (algebraMap L (W))) ≫ u := by
    change _ ≫ Spec.map _ ≫ η = _ ≫ Spec.map _ ≫ η
    rw [← Category.assoc,← Spec.map_comp,← Category.assoc,← Spec.map_comp]
    congr 2
    ext t
    exact i.commutes t
  have coord : i.toRingHom.comp ((algebraMap (F) (V)).comp (algebraMap (Polynomial K) (F))) =
      (algebraMap L (W)).comp b := by
    apply RingHom.ext
    intro t
    exact (i.commutes _).trans (congrArg (algebraMap L (W)) (IsFractionRing.lift_algebraMap inj t))
  obtain ⟨w,hw⟩ := finiteEtaleLift_of_fixed u Y (ℓ ≫ y.val) (by rw [Category.assoc,y.property]; exact compat) (by
    intro γ
    let τ := (γ.restrictScalars (F)).restrictNormal (V)
    have sq : γ.toRingHom.comp i.toRingHom = i.toRingHom.comp τ.toRingHom := by
      ext v
      exact ((γ.restrictScalars (F)).restrictNormal_commutes (V) v).symm
    have small := stalkAction_fixed_of_extension _ b _ coord τ γ sq _ (fixRow γ)
    let σ := τ.restrictNormal (GenericPoint K)
    have ker : σ ∈ (cyclicRowMonodromyField f m q).toIntermediateField.fixingSubgroup := by
      rw [cyclicRowMonodromyField_fixing]
      exact cyclicRowMonodromy_fixed_of_integralStalk f m q τ small
    have id : AlgEquiv.restrictNormalHom (cyclicRowMonodromyField f m q) σ = 1 := by
      change σ ∈ (AlgEquiv.restrictNormalHom _).ker
      rwa [IntermediateField.restrictNormalHom_ker]
    have same : curveGenericMonodromy K (j) σ • y = y := e.injective (by rw [act,id,one_mul])
    rw [curveGenericMonodromy_sourceAction] at same
    have py : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ y.val = y.val := congrArg Subtype.val same
    have ms : Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ ℓ = ℓ ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) := by
      rw [← Spec.map_comp,← Spec.map_comp]
      exact congrArg (fun h : (V) →+* (W) ↦ Spec.map (CommRingCat.ofHom h)) sq
    rw [← Category.assoc,ms,Category.assoc,py])
  refine ⟨w,?_⟩
  rw [← Category.assoc,hw]
  change (_ ≫ η) ≫ (j) = _
  rw [Category.assoc,puncturedLineGenericPoint_comp,← Category.assoc,← Spec.map_comp]
  exact congrArg (fun h : Polynomial K →+* L ↦ Spec.map (CommRingCat.ofHom h) ≫ parameterLineChart K)
    (RingHom.ext (IsFractionRing.lift_algebraMap inj))

end Row
end DimensionGrowth.Katz
